import Sixteen
import Mathlib

/-!
# Positivity of the spectral denominator

`ell P Q k = 1 - smoothing k * A k` where `A k` is the mean of a periodic
cosine sum over the three iterates of `nextK`. The mean is below 0.9995 in every
residue class and `0 ≤ smoothing k ≤ 1`, so no spectral cutoff is needed.
All finite checks use the kernel.
-/

noncomputable section
open scoped Real
open Finset

namespace Sixteen

/-- Rounded values of 2^20 cos(π n/72), n < 144, offset by 2^22, in base 2^24. -/
def cosDigits : ℕ := 0x4ffc1a4ff06a4fdcf54fc1c64f9ee94f746f4f426d4f08fb4ec8364e803d4e31324ddb3d4d7e884d1b3f4cb1934c41b84bcbe34b504f4acf384a48dc49bd7d492d5e4898c748000047635346c30b461f794578ea44cfb144241f43768942c7434216a34164fd40b2aa4000003f4d563e9b033de95d3d38bd3c89773bdbe13b304f3a871639e087393cf5389cad38000037673936d2a236428335b7243530c834afb134341d33be48334e6d32e4c13281783224c331cece317fc33137ca30f70530bd93308b91306117303e3a30230b300f963003e63000003003e6300f9630230b303e3a306117308b9130bd9330f7053137ca317fc331cece3224c332817832e4c1334e6d33be4834341d34afb13530c835b72436428336d2a2376739380000389cad393cf539e0873a87163b304f3bdbe13c89773d38bd3de95d3e9b033f4d5640000040b2aa4164fd4216a342c74343768944241f44cfb14578ea461f7946c30b4763534800004898c7492d5e49bd7d4a48dc4acf384b504f4bcbe34c41b84cb1934d1b3f4d7e884ddb3d4e31324e803d4ec8364f08fb4f426d4f746f4f9ee94fc1c64fdcf54ff06a4ffc1a500000

/-- The shifts with a nonzero value of alpha - 2 beta. -/
def ellList : List (ℕ × ℕ × ℤ) := [
  (8,0,386),(8,1,392),(8,2,393),(8,3,359),(8,4,315),(8,5,339),(8,6,20),(8,7,285),(9,0,76073),
  (9,1,69567),(9,2,66216),(9,3,14743),(9,4,5083),(9,5,5046),(9,6,533),(9,7,276),(10,0,63968562),
  (10,1,67526389),(10,2,48363012),(10,3,6102111),(10,4,2841321),(10,5,1006203),(10,6,7877),
  (10,7,53),(11,0,6808828),(11,1,25417254),(11,2,49011443),(11,3,44731846),(11,4,35415483),
  (11,5,25008967),(11,6,1190824),(11,7,1671),(12,0,479545),(12,1,1276966),(12,2,8260692),
  (12,3,36287863),(12,4,43668067),(12,5,72567316),(12,6,81149831),(12,7,9696867),(12,8,1433),
  (13,0,-28265986),(13,1,-6546770),(13,2,15518461),(13,3,62494506),(13,4,75943196),(13,5,54922702),
  (13,6,9113911),(13,7,17295),(14,0,-19192128),(14,1,23196716),(14,2,52471056),(14,3,50525754),
  (14,4,12152873),(14,5,1148421),(14,6,112453),(14,7,2),(15,0,34341548),(15,1,43108022),
  (15,2,45082564),(15,3,36203443),(15,4,20889601),(15,5,16769086),(15,6,712431),(15,7,473),
  (15,8,40),(16,0,10885862),(16,1,12706120),(16,2,10923147),(16,3,15642176),(16,4,28877125),
  (16,5,39409013),(16,6,49592884),(16,7,30679809),(16,8,1048564),(16,9,2164),(16,10,36),
  (17,0,-21800189),(17,1,-23531936),(17,2,-24567985),(17,3,-9178600),(17,4,-88857),(17,5,944121),
  (17,6,1426270),(17,7,5368007),(17,8,1056226),(17,9,144782),(17,10,1268),(18,0,-38691829),
  (18,1,-42226398),(18,2,-47969468),(18,3,-40614125),(18,4,-18551014),(18,5,-920414),(18,6,508078),
  (18,7,528790),(18,8,203009),(18,9,373614),(18,10,4762),(18,11,27),(18,17,-2394),(18,18,-39230),
  (19,0,-3433657),(19,1,-6936519),(19,2,-17175766),(19,3,-23694364),(19,4,-16134574),(19,5,2600624),
  (19,6,842659),(19,7,455737),(19,8,559631),(19,9,215428),(19,10,583313),(19,11,71),(19,17,-6520),
  (19,18,-562500),(19,19,-2868624),(20,0,1450674),(20,1,888571),(20,2,-2266965),(20,3,-8218442),
  (20,4,9905700),(20,5,24621132),(20,6,11180583),(20,7,845287),(20,8,1917181),(20,9,4275081),
  (20,10,85738156),(20,11,1651949),(20,18,-153780),(20,19,-6397808),(20,20,-22409488),
  (21,0,-111700),(21,1,-131878),(21,2,-988561),(21,3,-2322981),(21,4,7629830),(21,5,20402839),
  (21,6,7386314),(21,7,-8892006),(21,8,-8087994),(21,9,1098165),(21,10,113334312),(21,11,167684066),
  (21,12,11152),(21,18,-204506),(21,19,-7002044),(21,20,-35029038),(21,21,-39606868),
  (22,0,-17113878),(22,1,-15523269),(22,2,-6483129),(22,3,-981162),(22,4,-965816),(22,5,-399012),
  (22,6,-13252052),(22,7,-56255672),(22,8,-86641083),(22,9,-3414483),(22,10,66737107),
  (22,11,239944187),(22,12,479798),(22,18,-67876),(22,19,-2222198),(22,20,-16175410),
  (22,21,-20631640),(22,22,-19355794),(23,0,-22839599),(23,1,-21471637),(23,2,-16196540),
  (23,3,-5078761),(23,4,-683300),(23,5,-809398),(23,6,-7170267),(23,7,-69190144),(23,8,-118631759),
  (23,9,-43046958),(23,10,38763601),(23,11,253761174),(23,12,2690774),(23,18,-14304),
  (23,19,-943400),(23,20,-22761304),(23,21,-51448392),(23,22,-43916020),(23,23,-39200470),
  (24,0,-9185215),(24,1,-13047480),(24,2,-18008862),(24,3,-11799763),(24,4,-2266369),
  (24,5,-1440481),(24,6,-3038110),(24,7,-40600168),(24,8,-94958824),(24,9,-51266662),
  (24,10,23131849),(24,11,218094332),(24,12,3245879),(24,18,-11474),(24,19,-808494),
  (24,20,-28469824),(24,21,-67022020),(24,22,-56180728),(24,23,-38222500),(24,24,-34172414)]

/-- Upper bounds, in units of 10^-6 and offset by 8·10^6, base 2^24.
Row a, digit q is for the phase pair (a, 2 q + a % 2). -/
def ellRows : List ℕ := [
  0x6f7eda73b3177c98e48262e87fd1d17763f9712d4a720c2a7914bd817f9182c8917a1d47716803711daf7724217f442783ca8a7d41076eb8ed673353701da38163328ced848e8f7483ac666aae3f5994d2649665762c3e7c694f84bda884fe2b7050a56bad448340d08d49ee890620,
  0x7a1200836c957c152f73caeb71dd877820e8807b01837a8a7f713f77217571462e7538687f2d6883c1f8801c617864da70ecfb71130d7c9ce089b33689e4987be6586ce4e9666e956986e47a926791c6eb93cc7180fb2476028771a8f86c61977b2e9b913db688c0917732987a2701,
  0x70cfb174c8047d4a6283086380b9a1786c117200777249f3785d25801fe981efad7a850e728b447252bf784db180536e8522e1800de87304526abb9b70d4417f790d8998428baf6984a80171a87f647095701c42814b1485b6c889b06e8501c76afda85d81b56a33ea6d112b66d07d,
  0x7a120080cefd7a584272ca8870c05d767f737e9d2b81da507ebe4277ac5c71bef573c8a57c1caa80fd437ec0d278a6c87270a97199867983cc843c0f864fd97c2033700a856b4c5c6cec0e77dfb489a3288bf4ae7b9d2e7150626d9df4680bf972e2cb86dc1383ae9f78d00e7dd1bd,
  0x720d26754acd7c715281bb13803d2879046473286c73284577f1c47ed0eb822a4a7d9f8a76942874a19077c6867cc5da802cc17de18775c1946eb011715d917c02088302828352997f13a47192f2644b1569de9b771c907be723830be38842617cf999777fc683d0718706fa823d3f,
  0x7a120081a2b17c8a6a7624d77390da7789ae7e3799813e777f7f147aabca75381e748cdc79b8e07e0a617d7cb07a02237659d275450a78f520804082847eb27f97ed77a29275545b75c04979e3b98612ce8b9af8824fa87bad0679705471b97e72e6ed7dd5e77b9bd474eecf79ee5c,
  0x742e75767bcf7bb4ad80269c7ff7917ad71875f53c74fcbc76ecf77af6377e84c17d35c978f2e7774dc979152d7c09247e43ea7e33b87a8fd0749f2e732f2578faae7d91f27e7a9680657c7cfb2b743d6975852d7ceae87d3b5c7fa85484398c7c58d3741c5f76a65773bfd26e2c55,
  0x7a12007d38817a4e34768eea749d9976c6977b4ada7daf147d65fb7b81097802567623277856457b2b797b95737a4c6178a70b7770de77678d7a25087de4507c5300773f9a75cbbe7456c2721df077b6d07deeaf7abd107913e87aba6475606b73b2b47b8b887d69b57ce19f838508,
  0x765f19775e42796aa77b4af87b8a05792ada76c84576878f773b23791e167be5b77c4d6e7a491478c74f787bf078ed5179bffe7acd597b3a887912a1773e7779ccb27bbf0f7afd857cfc6b7c667b74c72971a02d7368bc70ebe67253ba7947d877db4e73a3a7753c1671c4936ccd8a,
  0x7a12007cc63c7bf69b7b2a367a4c777a65ef7baedb7c26337c0c457c129d7adb727992cf7a0dc57ae96e7b530a7b7e0b7b0dde7a5513795e8e7961767bafaa7ca30e7b557c7c22e97bfdfc790c827b37d17fa6e47e4fa67e614480872b7ba80f78a6ee7dfa8f7ff2a08114778801ef,
  0x7a655a7a96127a795f7a6bde7b19947b434c7b1d837b2fa97a4e1779766079c02f79b52a7998177a071279e49779d5d87a51467a89d77af1297a6bc178affa78ac827909f8789d3c7b6f807e2bca7c77077d2d3e7fddeb7e08537f2169842e388193e67cd1927d0228786690733c04,
  0x7a120077d69d784473797a8479c98279189d788ebb77e0e977fc87793bb279c56479f0ec7a2143791a497885e7795601798a6b79c5ea7a7e257a283979e12379bf7d789a277837e3776f9675347b760c3877db83765214775685797910750bf8725d34756c7e7370017138317639ed,
  0x7bd0957b96cb7a445378c3ab78c4bd79752d7a7afb7b7d007b0cca7a5b437a446c79accb7a410e7c19227bf9dc7b19627b25e179f5a178d35879e31f7b46877c8cf97db6fd7dd7f87df66d7c6d827894d67768a876c00772b3d77334a177f27b7744d77833ee7f56177fd5897c819e,
  0x7a12007919e179935a7af2dc7b9acd7b4b567aafcb7971b37915b17a026b7a5dd07b3f2e7c58557aa50178a81178d6157835aa77d44a7a05557b19f579d03378cb6f7825bc77c20377e12078ebad7bd8257d01657b1e777c9e1f7ef80a7bee5f7bac3b7f2f767b04f27614d8796e23,
  0x7a40f77a63737a0b0e79852b7990447978ee7a11647b283c7ab0677a09f2799c4c77568076759478ed317a403f7ac3a77caf057bf6da78b69c77f3dd78dc9f7906e079347979962d796f2377ccc876ed237aa7777e0dd57cbf957d950b7f0e2179967776db407bd3de7b4e6277bd09,
  0x7a12007aa8197a3f4e7a3ab67a30af7ac9de7b8c777a8045797c0979863d78be5579a1227cb3b97ca3707aa1657a7e7179443977dbc27aa0cf7db4747d30097bdf117b1a2b7a11cb7983a97af56d7dbf7f7cf31d78856377cd5178f70e770f3579a8a87fe9b27dbbca79bfb07d1003,
  0x79508579e3b07aa87f7b21ef7aca1278d9d978222779adb07a91d67bc7227d4a787b0be17835d3794b507a3dc37a51057c68f67c4c7378996c775439795f6a7b81967d70207f04d77e82227ad32d776d4f78ecbe7ae64c790f1b794e117a3a2575477c73a2bd79c0017aea3c785f4e,
  0x7a12007b0d1079908c782396774aa678a5557b4a5e7b4f4e7a177879912377b00d7778457b1d207c6c1b7a818f79c1c0780d6875a1f477831a7aebb47ad64878e01076f7c87516c1744d317653c87a92ea7be407791ba5789a9879844e77816478ecd57d54df7a3d2075582f77295b,
  0x7709a57856527a7fe37c3c9e7cabc47a293477f9f678c11b795bfe7a2d2f7bff567a3a3676cbe07774ef794a827a54217cfe367daf337a1cd8776d6f77b49478e8857a67a77ba50e7b68c678b56d75e516777dd97a927b7a83347b7b277cd6c078f14f770cce7b8fd27c631e7a4a07,
  0x7a12007d0b277adfab7948887836ed7913e77c2b8e7ce27a7b67b47aa6d678be0f779a8e7a7ff67c68507b25e77a9dbe79bb67782eb77a06487d8f3b7e92787d81557b987b79a5eb78bcc1799bb67c768f7dc1647b4c0e7a12ff7aa81a793bed7a646d7e95747d56827a4ad57c189b,
  0x782db579b7a07b5f667bce777c32e27a44bc77caaf78b0987a29b67b24f77d40ed7cdf287a0d0c79b76a7a6c3d7a459a7b42f37b544b78e18b775a497816957a18097c94527e0f987e32cc7cb8007a398b7a8d387ccaec7c98697cb2aa7d99207a862578470f7ae6e67b1373794bd6,
  0x7a12007b8215792cb878b9207844b977ce857a08377b239779c04179813079110d78295c79cfe37b405a7a436e79902b78bfd47773cf7824e179ab7679f4f6796ff2783fac778b127829227919627acc0e7babcc79171c76c3f276847f7516b975893e792f9f79782d7835d77a354f,
  0x76e92378db087a584179f7817b5b8a7b6db37949727981a67a33dc7943f7797671796c7c780a1c78683b79cdb27a95017bc9927c1fd57afe1f7a4df379f8b879ea0d7a192478e5e177377e76040c748f8e7579db78d0f37a2b597af4ff7c56f97a371077b0d478a71877fe2e7647ce,
  0x7a12007b9a687953747a12527a637878ed027a479e7ba2fd7a67757a78f97b04f47a1c847a44e17ab34079e16579b02d79e8cf7a1ca37b45657bed5b7b71b87aa85d79188f78415c7938657a1cde7b7f047d104e7bed437aa8017b444b7a74ee7a3dc77c87017c37687aa2a77bf77e,
  0x7940c77b13757baaa679cd007a8a7c7ac893789a6a78e16c7a26ab79aacd7a4d777b5ca27af9d67b1b507b432e7a4a5f795a7c78085976ccb977581478da5f7b295f7df3f47ecb007e5a167db0ef7b8b997a590a7b1d547a3c667961257a5d1d795bdc787ab57adf487b7e0a7a655f]

/-- Partial sums over the first coordinate, exact, offset by 2^54, in base 2^56. -/
def ellCols : List ℕ := [
  0x3fdf69202000003fb629e86000003f8e14c82000003f5591e48000003f88f03f8000003fecb1f78000003ffefec1a000003ffffdd2e00000400000000000004000000000000040000000000000400000000000004006213d3000004348510be00000413916004000003fa8a01cb000003ede871f8000003f868e4b20000040854a20f0000040f3fc1580000040bd6fc4800000408f2912b00000405b9731c00000402ab32de000003fd75a11100000,
  0x402096dfe00000404984369d12ce4070ee79050ad240a676f5519ac84070f1ae62066a401155760fa37a4000d8a27f950a400001ad179aae400000000000004000000000000040000000000000400000000000003ff9e8947217683ccdef54f9155e3edcb2a26883a54057bd7d3b5d9c411e68bb1cdd754090a60eecb1093feb6a23dec2d43fbda1c112ebbe3ff0d3e0ce6404402a986ce1a1354052541aca293f4056f792e55320405d90106b5bcf,
  0x3fdf69202000003fb770024231363f91fb36e0bf6a3f64f0e46edde43fa03708832bbc3ff40b43782e163fff91dac103ca3fffff96880a78400000000000004000000000000040000000000000400000000000004005fa5d2ba11842f1c97e99a83040e6573a9d2fc13fa76e05de1d6c3eeb70167464e53f4c61a65f0ab43f869c2185fce93f68bd2b748edd3f49d965afe1f43f12280a691d653f205f48e450053f56aebfd9761d3fab24ac38d0e6,
  0x402096dfe000004046fd967761244069530058448640899d7269140c4046e5bbfbd2bc40049bfb591da63fffe986a763203ffffefa416b82400000000000004000000000000040000000000000400000000000003ffa34c19b69223d716bf149baf93f71a3140e406c40592e765bae8e4102bbda2d75cb40af61166260cc40443f53e9f8c8403b6fcc4deb6a403129e69ce0a940385b54a8d38b40108a957ff41e3ffe9d8dea7c393fdd9a91715b64,
  0x3fdf69202000003fbb2c1b21ad023f9cebfcd0d7dc3f8bc0dc7cf4d83fd505e3d5d0084002cf62b0f0c84000852b36ccd4400001f687b9984000000000000040000000000000400000000000004000000000000040058bef779afe421333463de5d3402c870e13049c3fa73beb8975c03f1734f7bd6fc03f7a3a60ed963e40277b928e32b740656f3edc355e40962d8654051240c4984be3ab9f4097b5486e808f40516faa7e818e4014292330dcbd,
  0x402096dfe0000040421c649a42e2405b9522dc6fca405d7b14c16c4c40111291c17c083ff77b481d1fe63fff47503e12d83ffffe022f7d62400000000000004000000000000040000000000000400000000000003ffac11922ffa43e73598c85dc0c402cddf8fa957b4056b5439170d940c8a19b6fbf8140593975d4d5503ffbde73b7dd6e3fecc2f47141613fb1d4466f55d23f7a30b3b403ea3fcbf05285220e400aa8078e9213403cf513bad070,
  0x3fdf69202000003fc11d05d523f63faccea0cd6eb43fb818f58573b440027e3f38f20a400b59b940931c4000a4af28b72240000120255c08400000000000004000000000000040000000000000400000000000004004e70b16029a410876277223a33f919d62ff49343fad3769758a093f5a6676b22f7a3fc71fbda5e5a53fc4743fc574353f8d8315398c953fae7f1a42e4903fc0f112b0bd563fd7377e18ba6a3ff46b6642ee774009bfa0f7a304,
  0x402096dfe00000403b35c682f47e404a4be4ad0b764035cbf940e4c83ff3004d413e663ff4f5b5acd4363fffa6d80853fa400000349c7b5e400000000000004000000000000040000000000000400000000000003ffb787846006c3f6d049520a82c408ea4eb352ab5404d2cf4147df04082f0446c8ad74025dfaed57b654000a5dfc174f2403232d2e72e60403ce6eee248aa40625a2e5991b340415674e97ce340102f77ea004e3fe157d2d9bd8f,
  0x3fdf69202000003fc8db1f1000003fbeb5ed7000003fd72909800000400dccf6300000400833025000003ffffa324000003ffffe9ea00000400000000000004000000000000040000000000000400000000000004004239f7000004035e032f800003f74099d4800003fb9a6bb0000003f9d734fa000003fd9190d300000402f1cdf90000040278c7d600000400e71d91000003fd34116d800003f70ddb68800003f6957e99800003f7dda81380000,
  0x402096dfe000004032c21cb0452640388d8e1e54464021e2408e1b283ff9afc0bd00763ffbf994c7d63640004ff0b7eb42400001e2482216400000000000004000000000000040000000000000400000000000003ffc417f8f01e44008f25c04efec406c230875307c403ee14dd93d2340450edf0677a74030a54c14819d402b0661abf76d40234ca2cf610f401c594ca6ed1d4025d490208ccf406df18083a61a4079931a09bd9040887c9829066e,
  0x3fdf69202000003fd1df548334163fcf91764f6d3e3fdf21ee2aae2c3ff986c33291743fffdc2a7edfda3fff968763d23e3ffffe766294f84000000000000040000000000000400000000000004000000000000040035b1b2ba99c3fd82a537d3e663fc58084763a433fc8aa4649cb843fd52019804a3f3fe0a854e93a543f9f16c34514313f9fa0bba73e0b3fb6d668dcda2c3fe73d88b34765404b49c863ce0d4066fd26d3ea03404d4302f87614,
  0x402096dfe00000402954dc1d1e42402936f1a4920e4024dc7ceca7fc4014ced22eb16c40033c42b36e7240004d7c6c1cf04000008e4504d2400000000000004000000000000040000000000000400000000000003ffd03fdcb4e3840294909f959564004cea16d1aab403035ce6f35bd4015174ed8f2573fed1b2c838b9e3fe138004e94283fed8f25e0954b40013294752f983ff0c2ca0aaf6c3f9a3d65ddf42a3f80a36bcbab2f3f78ef6272a432,
  0x3fdf69202000003fdb8c55c000003fdce189a000003fd3c2394000003fdee75e2000003ffb3f2d8000003ffff1cdc0000040000095a00000400000000000004000000000000040000000000000400000000000004002a3501000003fecbcdd30000040282d32c000003fd6165fc000003ffab425c000004035bd0eb0000040907d774000004080197c9000004050c889200000401018fff000003fd2b9e56000003fe24b4bb00000400dfb3ad00000,
  0x402096dfe00000401f927862e1be401e4803dc4f564034f65372ebb44028b5975cd6d84004c7d3d5a69a3fffcb961e3f5c3ffffe9e20f5a2400000000000004000000000000040000000000000400000000000003ffdad6682ec9c3fee11327b900c3fbc68bade7b634024b90401e5e33ffc82fa835d8b3fdabf8143c8f63fcb2258e507ce3fc5078ff2b3ad3fc10578159b3c4001bfea5d8b304036d315b7e0ca401f3aa4799cab400f0a5c814914,
  0x3fdf69202000003fe53956fccbea3fe53f67ce94563fc31cd8c32bc43fd584e26cac603ffc2ac89fcc6240005b06e620ea400001899d6b084000000000000040000000000000400000000000004000000000000040020ae812c4a8403d0ca79fddfc404a25c904d12f3fdf443ab7850a4005b2069c4adf3fffe13051c9923fb1ca8822679b3fc954150a211d3ff9d1cdc9781840057183fab88940274b8059a7a54021eafdbae7993ffd896e1c83bc,
  0x402096dfe0000040162537cfbada40187f86b1c19e40421febde4e884026ccb1e2a2ae400291f09cf0f63fffabc58f44ca3ffffef151e376400000000000004000000000000040000000000000400000000000003ffe33421b7b703f9aaf0a95b8543fc1be9b08b0b2401dcc65db74bf3ffcef58c09851400ab97683b9b94026a94ff48557402b202900ca91402a35f26ca9c740080c9532a7613ffba6c053a258401758fb43afec402b0e5520cd90,
  0x3fdf69202000003fee3d8c7000003fe8979cb000003fbcae638000003fe0b1e5f000003ffe7ab6500000400023294000004000003620000040000000000000400000000000004000000000000040000000000000400198241000004083b3c16800004026ae24e800003fe474836000003ffd9e7340000040048d4cb0000040396869000000401f9eee4000003feac6469000003fd1d6bb4800003fbecf871800003fdafbf5f80000400198b0080000,
  0x402096dfe00000400db18dfd0b8240174dfd52712e403fda45a7e5e840164ca18bc5de4000ead41c13d6400022b2946bca4000009efd8a2e400000000000004000000000000040000000000000400000000000003ffe93436f18a83f6c2dd6bbb0e63ff3cc2050cd5140197a56b1305c40094d95c449d33fef37f5e22b533fe148f6b0a5e83fd4f119e1d7d03fe5f12e2aa362401fcc2ef0360d4017ea1da0d23d3fddaaed679a503fbab70105624b,
  0x3fdf69202000003ff5fba5aadc0a3fe8096032914c3fc81171fa8c4c3ff1f29ac70df63fff4f6eff6ce43fffa0cd1748de3ffffedfdaa3f840000000000000400000000000004000000000000040000000000000400149dbc9fd6640945e9a6ddc5d3ff6f92520b6cc3fe8d9a72a75f73feed2180dd0864011d8efda1a5b3fe43c5fba8bcb4001891ba6736b401e1384bd1b704010d9822f42aa400fd640c745964006ccb89d11893ff5d076c85cfc,
  0x402096dfe000004006caefe5bd1e401920f9241392402c89dd55c904400832bd64fc74400096ec3ac14e4000784b50b1d44000012a367d12400000000000004000000000000040000000000000400000000000003ffed15d67e7483f78f261e338c64013b262c38e6f4014530a626b6f4019b32f8718f93ff4d624dd18243ff422135a68e44017c4178dd0df401d9e616748723ff7aff8a289ce40032f461d75ce4023f6c64afe8b403a0dbba0395e,
  0x3fdf69202000003ffbec905e52fe3fe5767b0f28243fe0bc85830b283ffa9ed20a2ff83fffa1472f0f383fff9d5b49332c3fffff34b846684000000000000040000000000000400000000000004000000000000040011a1ac86502407008e6c21a2d3fed7687fcfb643feeef3cf68a403fddd5538290403ff61b035269c240260d9141cd493fe8983fc3caa23fc4909e0bfaee3fe590ff5c54614002eaef917f7140236798117e724033a626cf2343,
  0x402096dfe000004001e9be089edc401befe8d7a59640120b922a824440053861648a203fffee0ac21b2e400025f7916cd440000032248ef2400000000000004000000000000040000000000000400000000000003ffef4aefa198a3faafbe91b9cc740083d9f33de66400db70c6f9f90402983250b7a3d4025293a0563de4032d669f58a744011f728a1e8f63fff141d0f8873400271f103f8453ff43ab1a8c3703fd2b3fac8164b3fbb6aca04d09e,
  0x3fdf69202000003fffa8a93dceca3fe2e3ed013f023ff92523a3482c3ff9649fdd96704000a44fe925ae4000264bf5090e4000006977f588400000000000004000000000000040000000000000400000000000004001016d55f0a4403c1ce2e93b6e4005c87b27c4cd3ff538c24092063fd1274a4f05fd3fda4edac5f1663f9e17c5b2874b3ff7c7f71a11fb403214ff29cbc8401c357848e2ad3feface4be3a493fd339e977b8473fd3316df2354a,
  0x402096dfe000003fff631de2ed32401de28f7a13ca3fff616b4ed18840082cca1ef4923ffedecc467e3a3fff9b8dca8a3a3fffff26826ade400000000000004000000000000040000000000000400000000000003fff04397fadc43fd54a964c935c3fee992c87ca5d4008c42d99fc304031e4cd5f2585400510bee266373ff04b6c69400a3ff8c4f851b2da3ffdcbcbc346d8400d390855ceb74013f60cf31ad1401fc495aa39ca4023f213e68d43,
  0x3fdf69202000004000eec32000003fe1d826a0000040033e780000003ff72a304000004001524600000040007c4160000040000101e00000400000000000004000000000000040000000000000400000000000004000f9f0700000402479340000004015de008000003ff7f3099000003fcd24fd80000040105717800000406b8906900000400f66832000003fd2e0aac000003fca612db000003ffacb00c000004017ac09000000401a899e500000]

/-! ## The taper takes values in the unit interval -/

theorem sineWeight_nonneg {i : ℕ} (h : i ≤ 76) : 0 ≤ sineWeight i := by
  have h' : (i : ℝ) ≤ 76 := by exact_mod_cast h
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  calc π/76*(i:ℝ) ≤ π/76*76 := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = π := by ring

theorem sineWeight_sq : ∑ i ∈ range 76, sineWeight i ^ 2 = 38 := by
  have h := sine_progression 0
  have e : taperCoef ((0:ℕ):ℤ) = 1 := by simp [taperCoef]
  rw [e] at h
  simp only [Nat.sub_zero, add_zero, ← sq] at h
  linarith

theorem taper_unit (n : ℤ) : 0 ≤ taperCoef n ∧ taperCoef n ≤ 1 := by
  have key (n : ℕ) : 0 ≤ taperCoef n ∧ taperCoef n ≤ 1 := by
    rw [← sine_progression]
    constructor
    · refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => ?_)
      have := mem_range.mp hi
      exact mul_nonneg (sineWeight_nonneg (by omega)) (sineWeight_nonneg (by omega))
    · have h₁ : ∑ i ∈ range (76-n), sineWeight i ^ 2 ≤ 38 := by
        rw [← sineWeight_sq]
        exact sum_le_sum_of_subset_of_nonneg
          (range_subset_range.mpr (by omega)) fun _ _ _ => sq_nonneg _
      have h₂ : ∑ i ∈ range (76-n), sineWeight (i+n) ^ 2 ≤ 38 := by
        rw [← sineWeight_sq, ← sum_image (s := range (76-n)) (g := fun i => i+n)
          (f := fun i => sineWeight i ^ 2) (fun a _ b _ h => Nat.add_right_cancel h)]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have := mem_range.mp hi
        exact mem_range.mpr (by omega)
      have h₃ : ∑ i ∈ range (76-n), sineWeight (i+n) * sineWeight i ≤
          ∑ i ∈ range (76-n), (sineWeight (i+n) ^ 2 + sineWeight i ^ 2)/2 :=
        sum_le_sum fun i _ => by nlinarith [sq_nonneg (sineWeight (i+n) - sineWeight i)]
      rw [← sum_div, sum_add_distrib] at h₃
      linarith
  rcases le_total 0 n with h | h
  · simpa [Int.toNat_of_nonneg h] using key n.toNat
  · simpa [Int.toNat_of_nonneg (neg_nonneg.mpr h), taper_even] using key (-n).toNat

theorem smoothing_unit (k : Mode) : 0 ≤ smoothing k ∧ smoothing k ≤ 1 := by
  obtain ⟨a,a'⟩ := taper_unit (k 0)
  obtain ⟨b,b'⟩ := taper_unit (k 1)
  obtain ⟨c,c'⟩ := taper_unit (k 0 - k 1)
  unfold smoothing
  dsimp only
  constructor
  · positivity
  · linarith [(mul_le_of_le_one_left b a').trans b', (mul_le_of_le_one_left c a').trans c',
      (mul_le_of_le_one_left c b').trans c']

/-! ## Rounded cosines -/

def cosN (n : ℕ) : ℤ := ((cosDigits / 2^(24*(n%144)) % 2^24 : ℕ) : ℤ) - 2^22

theorem cosN_refl : (∀ n < 73, cosN (72-n) = -cosN n) ∧ (∀ n < 145, cosN (144-n) = cosN n) := by
  decide +kernel

theorem cosN_small : ∀ n : ℕ, n < 37 → |Real.cos (π*n/72) - cosN n/2^20| ≤ 1/2^19 := by
  intro n hn
  interval_cases n
  · rw [show cosN 0 = 1048576 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 1 = 1047578 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 2 = 1044586 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 3 = 1039605 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 4 = 1032646 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 5 = 1023721 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 6 = 1012847 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 7 = 1000045 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 8 = 985339 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 9 = 968758 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 10 = 950333 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 11 = 930098 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 12 = 908093 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 13 = 884360 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 14 = 858943 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 15 = 831891 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 16 = 803256 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 17 = 773091 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 18 = 741455 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 19 = 708408 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 20 = 674012 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 21 = 638333 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 22 = 601438 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 23 = 563399 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 24 = 524288 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 25 = 484179 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 26 = 443147 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 27 = 401273 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 28 = 358634 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 29 = 315313 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 30 = 271391 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 31 = 226953 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 32 = 182083 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 33 = 136867 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 34 = 91389 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 35 = 45738 by decide +kernel]; push_cast; dyadic_interval [prec := 40]
  · rw [show cosN 36 = 0 by decide +kernel]; push_cast; dyadic_interval [prec := 40]

theorem cosN_close (n : ℕ) : |Real.cos (π*n/72) - cosN n/2^20| ≤ 1/2^19 := by
  have h₁ (n : ℕ) (hn : n < 73) : |Real.cos (π*n/72) - cosN n/2^20| ≤ 1/2^19 := by
    rcases lt_or_ge n 37 with h | h
    · exact cosN_small n h
    have e := cosN_refl.1 n hn
    have g := cosN_small (72-n) (by omega)
    rw [e, Nat.cast_sub (by omega), show π*(((72:ℕ):ℝ)-n)/72 = π - π*n/72 by push_cast; ring,
      Real.cos_pi_sub, ← abs_neg] at g
    convert g using 2
    push_cast; ring
  have h₂ (n : ℕ) (hn : n < 144) : |Real.cos (π*n/72) - cosN n/2^20| ≤ 1/2^19 := by
    rcases lt_or_ge n 73 with h | h
    · exact h₁ n h
    have g := h₁ (144-n) (by omega)
    rwa [cosN_refl.2 n (by omega), Nat.cast_sub (by omega),
      show π*(((144:ℕ):ℝ)-n)/72 = 2*π - π*n/72 by push_cast; ring, Real.cos_two_pi_sub] at g
  have g := h₂ (n%144) (Nat.mod_lt _ (by norm_num))
  have e : cosN (n%144) = cosN n := by simp [cosN]
  have d : (n:ℝ) = (n%144 : ℕ) + 144*(n/144 : ℕ) := by exact_mod_cast (Nat.mod_add_div n 144).symm
  rw [e] at g
  rwa [d, show π*((n%144 : ℕ) + 144*(n/144 : ℕ))/72 =
    π*(n%144 : ℕ)/72 + (n/144 : ℕ)*(2*π) by ring, Real.cos_add_nat_mul_two_pi]

/-! ## Folding a phase by evenness and periodicity -/

def fold (N : ℕ) (k : ℤ) : ℕ := min (k % N).toNat (N - (k % N).toNat)

theorem fold_spec {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∃ q : ℤ, k = fold N k + N*q ∨ k = -fold N k + N*q := by
  have h₀ := Int.emod_nonneg k (show (N:ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos k (show (0:ℤ) < N by omega)
  have h₂ := Int.emod_add_mul_ediv k N
  unfold fold
  rcases le_total (k % N).toNat (N - (k % N).toNat) with h | h
  · exact ⟨k/N, Or.inl (by rw [min_eq_left h]; omega)⟩
  · refine ⟨k/N+1, Or.inr ?_⟩
    rw [min_eq_right h, mul_add]
    omega

theorem fold_mod (N : ℕ) (k : ℤ) (l : ℤ) (h : k % N = l % N) : fold N k = fold N l := by
  unfold fold; rw [h]

theorem cos_fold {N : ℕ} (hN : 0 < N) (k : ℤ) (i : ℕ) :
    Real.cos (2*π*k*i/N) = Real.cos (2*π*(fold N k : ℕ)*i/N) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨q,h | h⟩ := fold_spec hN k
  · have hr : (k:ℝ) = (fold N k : ℕ) + N*q := by exact_mod_cast h
    rw [show 2*π*k*i/N = 2*π*(fold N k : ℕ)*i/N + ((q*i : ℤ):ℝ)*(2*π) by
      rw [hr]; push_cast; field_simp, Real.cos_add_int_mul_two_pi]
  · have hr : (k:ℝ) = -(fold N k : ℕ) + N*q := by exact_mod_cast h
    rw [show 2*π*k*i/N = -(2*π*(fold N k : ℕ)*i/N) + ((q*i : ℤ):ℝ)*(2*π) by
      rw [hr]; push_cast; field_simp, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-! ## The periodic sum -/

def ellInt (a m : ℕ) : List (ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | s :: l => s.2.2 * (cosN (3*s.1*a) * cosN (s.2.1*m)) + ellInt a m l

def ellReal (a m : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℝ :=
  (l.map fun s => (s.2.2 : ℝ) * (Real.cos (π*a*s.1/24) * Real.cos (π*m*s.2.1/72))).sum

def ellMass (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun s => |s.2.2|).sum

theorem cosN_product (a m i j : ℕ) :
    |Real.cos (π*a*i/24) * Real.cos (π*m*j/72) - cosN (3*i*a) * cosN (j*m)/2^40| ≤ 1/2^17 := by
  have h := cosN_close (3*i*a)
  have g := cosN_close (j*m)
  rw [show π*((3*i*a : ℕ):ℝ)/72 = π*a*i/24 by push_cast; ring] at h
  rw [show π*((j*m : ℕ):ℝ)/72 = π*m*j/72 by push_cast; ring] at g
  have bx := Real.abs_cos_le_one (π*a*i/24)
  have by' := Real.abs_cos_le_one (π*m*j/72)
  generalize Real.cos (π*a*i/24) = x at *
  generalize Real.cos (π*m*j/72) = y at *
  have e : x*y - cosN (3*i*a) * cosN (j*m)/2^40 =
      (x - cosN (3*i*a)/2^20)*y + x*(y - cosN (j*m)/2^20) -
        (x - cosN (3*i*a)/2^20)*(y - cosN (j*m)/2^20) := by ring
  rw [e]
  generalize x - cosN (3*i*a)/2^20 = u at *
  generalize y - cosN (j*m)/2^20 = v at *
  have h₁ : |u*y| ≤ 1/2^19 * 1 := by
    rw [abs_mul]; exact mul_le_mul h by' (abs_nonneg _) (by norm_num)
  have h₂ : |x*v| ≤ 1 * (1/2^19) := by
    rw [abs_mul]; exact mul_le_mul bx g (abs_nonneg _) (by norm_num)
  have h₃ : |u*v| ≤ 1/2^19 * (1/2^19) := by
    rw [abs_mul]; exact mul_le_mul h g (abs_nonneg _) (by norm_num)
  calc |u*y+x*v-u*v| ≤ |u*y+x*v| + |u*v| := abs_sub _ _
    _ ≤ |u*y| + |x*v| + |u*v| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 1/2^17 := by norm_num at h₁ h₂ h₃ ⊢; linarith

theorem ellInt_close (a m : ℕ) (l : List (ℕ × ℕ × ℤ)) :
    |ellReal a m l - (ellInt a m l : ℝ)/2^40| ≤ (ellMass l : ℝ)/2^17 := by
  induction l with
  | nil => simp [ellReal,ellInt,ellMass]
  | cons s l ih =>
    have h := cosN_product a m s.1 s.2.1
    have g : |(s.2.2:ℝ) * (Real.cos (π*a*s.1/24) * Real.cos (π*m*s.2.1/72) -
        cosN (3*s.1*a) * cosN (s.2.1*m)/2^40)| ≤ |(s.2.2:ℝ)| * (1/2^17) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    simp only [ellReal,ellInt,ellMass,List.map_cons,List.sum_cons] at ih ⊢
    simp only [Int.cast_add,Int.cast_mul,Int.cast_abs]
    have t := (abs_add_le _ _).trans (add_le_add g ih)
    refine le_of_eq_of_le (congrArg _ ?_) (t.trans_eq ?_) <;> ring

theorem ellMass_eq : ellMass ellList = 4436416035 := by decide +kernel

/-- Upper bound for the periodic sum, in units of 10^-6. -/
def ellBound (a m : ℕ) : ℤ :=
  ((ellRows.getD a 0 / 2^(24*(m/2)) % 2^24 : ℕ) : ℤ) - 8000000

/-- The part of the sum with second coordinate j, before the factor in m. -/
def ellCol (a j : ℕ) : List (ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | s :: l => (if s.2.1 = j then s.2.2 * cosN (3*s.1*a) else 0) + ellCol a j l

theorem ellInt_cols (a m : ℕ) (l : List (ℕ × ℕ × ℤ)) (h : ∀ s ∈ l, s.2.1 < 25) :
    ellInt a m l = ∑ j ∈ range 25, ellCol a j l * cosN (j*m) := by
  induction l with
  | nil => simp [ellInt,ellCol]
  | cons s l ih =>
    simp only [ellInt,ellCol,add_mul,sum_add_distrib,ite_mul,zero_mul]
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (h s (by simp))),
      ih fun t ht => h t (by simp [ht])]
    ring

def colAt (a j : ℕ) : ℤ := ((ellCols.getD a 0 / 2^(56*j) % 2^56 : ℕ) : ℤ) - 2^54

/-- The sum over j < n from the table. -/
def colSum (a m : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => colSum a m n + colAt a n * cosN (n*m)

theorem colSum_eq (a m n : ℕ) : colSum a m n = ∑ j ∈ range n, colAt a j * cosN (j*m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [colSum,ih,sum_range_succ]

theorem ellList_small : ∀ s ∈ ellList, s.2.1 < 25 := by decide +kernel
theorem cols_checked : ∀ a < 25, ∀ j < 25, ellCol a j ellList = colAt a j := by decide +kernel
theorem bound_checked : ∀ a < 25, ∀ m < 73, a % 2 = m % 2 →
    colSum a m 25 ≤ ellBound a m * (1000*2^40) := by decide +kernel

theorem ellBound_checked {a m : ℕ} (ha : a < 25) (hm : m < 73) (h : a % 2 = m % 2) :
    ellInt a m ellList ≤ ellBound a m * (1000*2^40) := by
  rw [ellInt_cols a m _ ellList_small,
    sum_congr rfl fun j hj => by rw [cols_checked a ha j (mem_range.mp hj)],← colSum_eq]
  exact bound_checked a ha m hm h

theorem ellBound_real {a m : ℕ} (ha : a < 25) (hm : m < 73) (h : a % 2 = m % 2) :
    ellReal a m ellList/1000000000 ≤ (ellBound a m + 34)/1000000 := by
  have g := (abs_le.mp (ellInt_close a m ellList)).2
  have c : (ellInt a m ellList : ℝ) ≤ ellBound a m * (1000*2^40) := by
    exact_mod_cast ellBound_checked ha hm h
  rw [ellMass_eq] at g
  norm_num at g c ⊢
  linarith

/-- The literal list agrees with the nonzero entries of `shifts`. -/
theorem ellList_eq : ((List.finRange 325).map fun i =>
    ((shifts i).i,(shifts i).j,((shifts i).alpha:ℤ)-2*(shifts i).beta)).filter
      (fun s => s.2.2 ≠ 0) = ellList := by decide +kernel

theorem filter_sum {l : List (ℕ × ℕ × ℤ)} (f : ℕ → ℕ → ℝ) :
    ((l.filter (fun s => s.2.2 ≠ 0)).map fun s => (s.2.2:ℝ)*f s.1 s.2.1).sum =
      (l.map fun s => (s.2.2:ℝ)*f s.1 s.2.1).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s.2.2 = 0
    · simp [h] at ih ⊢; exact ih
    · simp [h] at ih ⊢; exact ih

attribute [local irreducible] ellList shifts ellRows ellCols cosDigits

def ellSum (k : Mode) :=
  ∑ i, ((shifts i).alpha - 2*(shifts i).beta : ℝ)/1000000000 * cosinePair (shifts i) k

theorem ellSum_eq (k : Mode) : ellSum k =
    ellReal (fold 48 (k 0)) (fold 144 (2*k 1-k 0)) ellList/1000000000 := by
  let f := fun i j : ℕ => Real.cos (π*(fold 48 (k 0):ℕ)*i/24) *
    Real.cos (π*(fold 144 (2*k 1-k 0):ℕ)*j/72)
  have hc (s : Shift) : cosinePair s k = f s.i s.j := by
    have h₁ := cos_fold (N := 48) (by norm_num) (k 0) s.i
    have h₂ := cos_fold (N := 144) (by norm_num) (2*k 1-k 0) s.j
    have e₁ (x : ℝ) : 2*π*x*s.i/((48:ℕ):ℝ) = π*x*s.i/24 := by push_cast; ring
    have e₂ (x : ℝ) : 2*π*x*s.j/((144:ℕ):ℝ) = π*x*s.j/72 := by push_cast; ring
    rw [e₁,e₁] at h₁
    rw [e₂,e₂] at h₂
    push_cast at h₂
    exact congrArg₂ (· * ·) h₁ h₂
  have h := filter_sum (l := (List.finRange 325).map fun i =>
    ((shifts i).i,(shifts i).j,((shifts i).alpha:ℤ)-2*(shifts i).beta)) f
  rw [ellList_eq,List.map_map] at h
  change ellReal _ _ ellList = _ at h
  rw [h,ellSum,← List.ofFn_eq_map,List.sum_ofFn,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hc]
  simp only [Function.comp]
  push_cast
  ring

theorem fold_parity {N : ℕ} (hN : 0 < N) (h : N % 2 = 0) (k : ℤ) :
    ((fold N k : ℕ) : ℤ) % 2 = k % 2 := by
  obtain ⟨c,rfl⟩ : ∃ c, N = 2*c := ⟨N/2,by omega⟩
  obtain ⟨q,e⟩ := fold_spec hN k
  have a : (((2*c : ℕ):ℤ)*q) = 2*(c*q) := by push_cast; ring
  rw [a] at e
  generalize (c:ℤ)*q = z at e
  omega

theorem fold_lt {N : ℕ} (k : ℤ) : fold N k < N/2+1 := by unfold fold; omega

theorem ellSum_le (k : Mode) : ellSum k ≤
    (ellBound (fold 48 (k 0)) (fold 144 (2*k 1-k 0)) + 34)/1000000 := by
  rw [ellSum_eq]
  apply ellBound_real (fold_lt _) (fold_lt _)
  have h₁ := fold_parity (N := 48) (by norm_num) (by norm_num) (k 0)
  have h₂ := fold_parity (N := 144) (by norm_num) (by norm_num) (2*k 1-k 0)
  omega

/-! ## Every residue class of the three-term mean -/

def ellAt (x y : ℤ) : ℤ := ellBound (fold 48 x) (fold 144 (2*y-x))

/-- Negation and the shift (48,96) fix all three phases, so 0 ≤ x ≤ 24 suffices. -/
theorem mean_checked : ∀ x < 25, ∀ y < 144,
    ellAt (x:ℕ) (y:ℕ) + ellAt (-(y:ℤ)) ((x:ℤ)-y) + ellAt ((y:ℤ)-x) (-(x:ℤ)) < 2998800 := by
  decide +kernel

theorem fold_neg {N : ℕ} (hN : 0 < N) (k : ℤ) : fold N (-k) = fold N k := by
  have h₀ := Int.emod_nonneg k (show (N:ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos k (show (0:ℤ) < N by omega)
  unfold fold
  by_cases h : k % N = 0
  · rw [Int.emod_eq_zero_of_dvd ((dvd_neg).mpr (Int.dvd_of_emod_eq_zero h)),h]
  · have e : (-k) % N = N - k % N := by
      rw [← Int.emod_eq_of_lt (a := N - k % N) (b := N) (by omega) (by omega)]
      apply Int.emod_emod_of_dvd _ (dvd_refl (N:ℤ)) |>.symm.trans
      rw [Int.emod_emod_of_dvd _ (dvd_refl (N:ℤ))]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have := Int.emod_add_mul_ediv k N
      rw [show -k-(N-k%N) = N*(-(k/N)-1) by linear_combination this]
      exact Int.mul_emod_right _ _
    rw [e]; omega

theorem ellAt_shift {x y x' y' : ℤ} (hx : x % 48 = x' % 48)
    (hy : (2*y-x) % 144 = (2*y'-x') % 144) : ellAt x y = ellAt x' y' := by
  unfold ellAt
  rw [fold_mod 48 x x' (by push_cast; omega),fold_mod 144 (2*y-x) (2*y'-x') (by push_cast; omega)]

theorem ellAt_neg (x y : ℤ) : ellAt (-x) (-y) = ellAt x y := by
  unfold ellAt
  rw [fold_neg (by norm_num),show 2*(-y)-(-x) = -(2*y-x) by ring,fold_neg (by norm_num)]

theorem mean_lt (x y : ℤ) :
    ellAt x y + ellAt (-y) (x-y) + ellAt (y-x) (-x) < 2998800 := by
  have hf := fold_lt (N := 48) x
  have aux (q z : ℤ) (h : x = z*fold 48 x + 48*q) (hz : z = 1 ∨ z = -1) :
      ellAt x y + ellAt (-y) (x-y) + ellAt (y-x) (-x) < 2998800 := by
    generalize fold 48 x = f at h hf
    let r := (z*(y-96*q)) % 144
    have h₀ : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have h₁ : r < 144 := Int.emod_lt_of_pos _ (by norm_num)
    have h₂ : ∃ t, z*(y-96*q) = r + 144*t :=
      ⟨_,(Int.emod_add_mul_ediv _ _).symm⟩
    obtain ⟨t,h₂⟩ := h₂
    have g := mean_checked f (by omega) r.toNat (by omega)
    rw [Int.toNat_of_nonneg h₀] at g
    clear_value r
    rcases hz with rfl | rfl
    · rw [ellAt_shift (x' := f) (y' := r) (by omega) (by omega),
        ellAt_shift (x := -y) (x' := -r) (y' := f-r) (by omega) (by omega),
        ellAt_shift (x := y-x) (x' := r-f) (y' := -f) (by omega) (by omega)]
      exact g
    · rw [← ellAt_neg x,← ellAt_neg (-y),← ellAt_neg (y-x),
        ellAt_shift (x' := f) (y' := r) (by omega) (by omega),
        ellAt_shift (x := -(-y)) (x' := -r) (y' := f-r) (by omega) (by omega),
        ellAt_shift (x := -(y-x)) (x' := r-f) (y' := -f) (by omega) (by omega)]
      exact g
  obtain ⟨q,h | h⟩ := fold_spec (N := 48) (by norm_num) x
  · exact aux q 1 (by push_cast at h; omega) (Or.inl rfl)
  · exact aux q (-1) (by push_cast at h; omega) (Or.inr rfl)

theorem ell_eq (k : Mode) : ell P Q k =
    1 - smoothing k * ((ellSum k + ellSum (nextK k) + ellSum (nextK (nextK k)))/3) := by
  unfold ell P Q ellSum
  rw [multiplier_formula,multiplier_formula,← sum_add_distrib,← sum_add_distrib,sum_div,mul_sum,
    mul_sum,sub_add,← sum_sub_distrib]
  refine congrArg (fun t : ℝ => 1 - t) ?_
  refine sum_congr rfl fun i _ => ?_
  rw [shift_formula]
  ring

attribute [local irreducible] ellSum

theorem third_lt {s t u : ℝ} {a b c : ℤ} (h₀ : s ≤ (a+34)/1000000) (h₁ : t ≤ (b+34)/1000000)
    (h₂ : u ≤ (c+34)/1000000) (h : a+b+c < 2998800) : (s+t+u)/3 < 1 := by
  have hr : (a:ℝ)+b+c < 2998800 := by exact_mod_cast h
  linarith

theorem ellMean_lt (k : Mode) :
    (ellSum k + ellSum (nextK k) + ellSum (nextK (nextK k)))/3 < 1 := by
  have h₂ := ellSum_le (nextK (nextK k))
  have e₀ : nextK (nextK k) 0 = k 1-k 0 := by simp [nextK]
  have e₁ : nextK (nextK k) 1 = -k 0 := by simp [nextK]; ring
  rw [e₀,e₁] at h₂
  exact third_lt (ellSum_le k) (ellSum_le (nextK k)) h₂ (mean_lt (k 0) (k 1))

/-- The first hypothesis of `sixteen_coverable`. -/
theorem ell_pos : ∀ k, 0 < ell P Q k := by
  intro k
  obtain ⟨a,b⟩ := smoothing_unit k
  rw [ell_eq,sub_pos]
  rcases le_or_gt ((ellSum k + ellSum (nextK k) + ellSum (nextK (nextK k)))/3) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos a h).trans_lt one_pos
  · exact (mul_le_of_le_one_left h.le b).trans_lt (ellMean_lt k)

end Sixteen

#print axioms Sixteen.ell_pos
