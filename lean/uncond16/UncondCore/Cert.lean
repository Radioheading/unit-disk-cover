import UncondCore.Final
import UncondCore.Plan

/-!
# The certificate

All intervals of the plan are checked in parallel. Nothing in the plan needs a proof:
the checker verifies every claim it uses.
-/
namespace Cert

/-- One interval: left end, right end, refinement threshold, parts for R. -/
structure Piece where
  l : Int
  r : Int
  thr : Int
  parts : Nat

/-- The plan as consecutive intervals. Its entries are the right end in units of 2^-16,
the threshold in units of 10^-9, and the number of parts. -/
def pieces : Int → List (Nat × Nat × Nat) → List Piece
  | _, [] => []
  | l, (r, t, N) :: L => ⟨l, r * 4294967296, t * 79228162514264337593, N⟩ :: pieces (r * 4294967296) L

def lastEnd : Int → List (Nat × Nat × Nat) → Int
  | l, [] => l
  | _, (r, _, _) :: L => lastEnd (r * 4294967296) L

def pieceOK (E : Env) (q : Piece) : Bool :=
  rmin ≤ q.l && q.r ≤ 2 ^ 64 && radialOK E.trm q.l q.r (boundD E.ang E.vel q.l q.r q.thr) q.parts

/-- D + R < -3/64 on [0,60]: the coefficients of R, the radii in [0,1/1024] (where D ≤ 4),
and all intervals of the plan from 1/1024 to at least 60. -/
def certOK (h nn : Nat) : Bool :=
  let E := mkEnv h
  specCheck nn && radialOK E.trm 0 rmin (4 * one, 4 * one) 1 &&
    60 * one ≤ lastEnd rmin plan && (parMap (pieceOK E) (pieces rmin plan)).all id

end Cert
