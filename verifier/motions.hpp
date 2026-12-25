#pragma once
#include "arcs.hpp"
#include <cassert>
int inside[7][13];
int label(int i,int j){
    if(abs(i)<=3&&abs(i)+abs(j)<=6)return inside[i+3][j+6];
    for(int h=0;h<6;h++){
        if(i>0&&-i<=j&&j<i)return 37+2*h+(j!=-i);
        int a=(i+j)/2;j=(j-3*i)/2;i=a;
    }
    std::abort();
}
struct Location{
    int i,j;
    V z() const{return {rt*i,j};}
};
struct Cell{int y,s;double factor;};
struct Mode{
    int v[98];
    vector<Cell> cells;
    int proj(int i,int j,int k)const{
        int h=label(i,j);
        return k==0?v[h]:k==1?v[49+h]:v[h]-v[49+h];
    }
    void validate()const{
        for(int z:v)assert(-1140<=z&&z<=1140);
        for(int h=0;h<49;h++)assert(abs(v[h]-v[h+49])<=1140);
        assert(proj(0,0,0)+proj(0,0,1)==1440);
        assert(abs(proj(0,0,2))<=360);
        for(int i=-9;i<=9;i++)for(int j=-18;j<=18;j++)if((i+j)%2==0){
            assert(proj(i,j,0)<=proj(i+1,j+1,0));
            assert(proj(i,j,1)<=proj(i+1,j-1,1));
            assert(proj(i,j,2)<=proj(i,j+2,2));
        }
    }
    Disk moved(Location l)const{
        int u=proj(l.i,l.j,0),w=proj(l.i,l.j,1);
        return {l.z(),{rat(u+w,1440),rt*rat(u-w,1440)},!l.i&&!l.j,!u&&!w};
    }
};
vector<Mode> modes;
void setup(){
    int k=0;
    for(int i=-3;i<=3;i++)for(int j=-6;j<=6;j++)
        if((i+j)%2==0&&abs(i)+abs(j)<=6)inside[i+3][j+6]=k++;
    assert(k==37);
    std::ifstream input("motions.txt");
    int n;assert((input>>n)&&n>0&&n<=256);
    modes.resize(n);
    for(auto& m:modes){
        for(int& z:m.v)assert((input>>z));
        m.validate();
    }
    for(int y=0;y<16;y++)for(int s=0;s<16;s++){
        int count;assert((input>>count)&&count>0&&count<=n);
        long long sum=0;
        while(count--){
            int a,w;assert((input>>a>>w)&&a>=0&&a<n&&w>=0&&w<=1000000000);
            sum+=w;
            auto speed=modes[a].moved({0,0}).velocity;
            Domain box(y,s,1,{1,0},speed);
            I factor=240*weight[y*16+s]*rt*rat(w,1000000000)/(256*2*pi);
            modes[a].cells.push_back({y,s,factor.r});
        }
        assert(sum==1000000000);
    }
    std::string end;assert(!(input>>end)&&input.eof());
}
vector<Job> makeJobs(int l,int r){
    vector<Job> jobs;
    I ds=I(l,r)/1000000;
    for(int i=-37;i<=37;++i)for(int j=-63;j<=63;++j)if((i+j)%2==0){
        Location z{i,j};
        I dist=(z.z()-V{1,.25}).norm();
        if((dist-ds).lowabs()>1.3125)continue;
        Disk before{z.z(),zero,i==0&&j==0,true};
        for(const auto& mode:modes){
            auto disk=mode.moved(z);
            if(disk.stationary)continue;
            V speed=mode.moved({0,0}).velocity;
            vector<Disk> final{disk};
            for(int k=-1;k<=1;k++)for(int m:{-1,1}){
                Location other{i+k,j+(k==0?2:1)*m};
                int u=mode.proj(other.i,other.j,k==0?2:k==m?0:1);
                if((k?k:m)*u<0)final.push_back(mode.moved(other));
            }
            for(auto c:mode.cells)jobs.push_back({speed,before,final,c.factor,c.y,c.s});
        }
    }
    return jobs;
}
