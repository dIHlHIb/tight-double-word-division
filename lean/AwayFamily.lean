import AwayGap
/-! Let d=2^k. At p=2k+6 put i=16(d-1), at p=2k+7 put i=32(d-1).
In either case j=d+1, and 4ij just misses N. -/
namespace Division.Away
open Binary
set_option maxHeartbeats 1800000

variable (odd : Bool) (d : Int)
def N := (if odd then 128 else 64)*(d*d)
def R := N odd d*N odd d
def x := R odd d+ (if odd then 66*d-62 else 34*d-30)*N odd d
def y := R odd d+ (2*d+2)*N odd d
def t := R odd d+ (if odd then 64*d-64 else 32*d-32)*N odd d
def A := N odd d-(if odd then 56*d-193 else 24*d-97)
def B := N odd d-2*d
def E := N odd d-(if odd then 128 else 64)
def V := N odd d+(if odd then 62*d-64 else 30*d-32)
def L := if odd then 62*d-192 else 30*d-96
def H := N odd d+6*d+2
def D := 3*N odd d+6*d+4

theorem data (h : 128 ≤ d) (div : 8 ∣ d) :
    Data (N odd d) (R odd d) (x odd d) (A odd d) (y odd d) (B odd d) (t odd d)
      (E odd d) (V odd d) (L odd d) (H odd d) (D odd d) := by
  have pos : 0 < d := by omega
  have b := Int.mul_pos pos pos
  have c := Int.mul_pos pos b
  have f := Int.mul_pos pos c
  have g := Int.mul_pos pos f
  have grow {u : Int} (p : 0 < u) : 128*u ≤ d*u :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have h₁ := grow pos; have h₂ := grow b; have h₃ := grow c
  have h₄ := grow f; have h₅ := grow g
  have dn : 8 ∣ N odd d := Int.dvd_trans div (Int.dvd_trans (times d d) (times ..))
  have grid (m : Int) (hm : 2 ∣ m) : 2*N odd d ∣ R odd d+m*N odd d :=
    Int.dvd_add (mult (Int.dvd_trans (by decide : (2:Int) ∣ 8) dn) _) (mult hm _)
  have hs : 256 ≤ N odd d ∧ 128*d ≤ N odd d := by unfold N; split <;> omega
  refine ⟨rfl,hs.1,?_,?_,?_,?_,?_,?_,?_,grid _ ?_,grid _ ?_,grid _ ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    cases odd <;>
      try simp only [x,y,t,A,B,V,E,L,H,D,R,if_true,Bool.false_eq_true,if_false,true_and,and_true]
  all_goals
    first | omega | skip
  all_goals
    simp only [N,if_true,Bool.false_eq_true,if_false,Int.add_mul,Int.mul_add,
      Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.one_mul,
      Int.mul_left_comm d 2,Int.mul_comm d 2,
      Int.mul_left_comm d 3,Int.mul_comm d 3,
      Int.mul_left_comm d 4,Int.mul_comm d 4,
      Int.mul_left_comm d 6,Int.mul_comm d 6,
      Int.mul_left_comm d 7,Int.mul_comm d 7,
      Int.mul_left_comm d 8,Int.mul_comm d 8,
      Int.mul_left_comm d 9,Int.mul_comm d 9,
      Int.mul_left_comm d 16,Int.mul_comm d 16,
      Int.mul_left_comm d 24,Int.mul_comm d 24,
      Int.mul_left_comm d 30,Int.mul_comm d 30,
      Int.mul_left_comm d 32,Int.mul_comm d 32,
      Int.mul_left_comm d 34,Int.mul_comm d 34,
      Int.mul_left_comm d 56,Int.mul_comm d 56,
      Int.mul_left_comm d 62,Int.mul_comm d 62,
      Int.mul_left_comm d 64,Int.mul_comm d 64,
      Int.mul_left_comm d 66,Int.mul_comm d 66,
      Int.mul_left_comm d 96,Int.mul_comm d 96,
      Int.mul_left_comm d 97,Int.mul_comm d 97,
      Int.mul_left_comm d 128,Int.mul_comm d 128,
      Int.mul_left_comm d 192,Int.mul_comm d 192,
      Int.mul_left_comm d 193,Int.mul_comm d 193,
      Int.mul_left_comm d 256,Int.mul_comm d 256] <;> omega

theorem gap (h : 128 ≤ d) :
    d*(9*(x odd d-A odd d)-
      discrepancy (R odd d) (x odd d) (A odd d) (y odd d) (B odd d) (t odd d) (N odd d)) <
      32*(x odd d-A odd d) := by
  have pos : 0 < d := by omega
  have b := Int.mul_pos pos pos
  have c := Int.mul_pos pos b
  have grow {u : Int} (p : 0 < u) : 128*u ≤ d*u :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have h₁ := grow pos; have h₂ := grow b; have h₃ := grow c
  cases odd <;>
    simp only [discrepancy,x,y,t,A,B,R,N,if_true,Bool.false_eq_true,if_false,
      Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.one_mul,
      Int.mul_left_comm d 2,Int.mul_comm d 2,
      Int.mul_left_comm d 3,Int.mul_comm d 3,
      Int.mul_left_comm d 4,Int.mul_comm d 4,
      Int.mul_left_comm d 6,Int.mul_comm d 6,
      Int.mul_left_comm d 7,Int.mul_comm d 7,
      Int.mul_left_comm d 8,Int.mul_comm d 8,
      Int.mul_left_comm d 9,Int.mul_comm d 9,
      Int.mul_left_comm d 16,Int.mul_comm d 16,
      Int.mul_left_comm d 24,Int.mul_comm d 24,
      Int.mul_left_comm d 30,Int.mul_comm d 30,
      Int.mul_left_comm d 32,Int.mul_comm d 32,
      Int.mul_left_comm d 34,Int.mul_comm d 34,
      Int.mul_left_comm d 56,Int.mul_comm d 56,
      Int.mul_left_comm d 62,Int.mul_comm d 62,
      Int.mul_left_comm d 64,Int.mul_comm d 64,
      Int.mul_left_comm d 66,Int.mul_comm d 66,
      Int.mul_left_comm d 96,Int.mul_comm d 96,
      Int.mul_left_comm d 97,Int.mul_comm d 97,
      Int.mul_left_comm d 128,Int.mul_comm d 128,
      Int.mul_left_comm d 192,Int.mul_comm d 192,
      Int.mul_left_comm d 193,Int.mul_comm d 193,
      Int.mul_left_comm d 256,Int.mul_comm d 256] <;> omega

#print axioms data
#print axioms gap
end Division.Away
