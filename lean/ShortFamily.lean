import ShortGap
/-! Explicit witnesses. For even p use p=2k+4, i=4d-7, j=d+2.
For odd p use p=2k+5, i=8d-15, j=d+2. Here d=2^k. -/
namespace Division.Short
open Binary
set_option maxHeartbeats 1800000

variable (odd two : Bool) (d : Int)
def N := (if odd then 32 else 16)*(d*d)
def R := N odd d*N odd d
def x := R odd d+ (if odd then 18*d-24 else 10*d-8)*N odd d
def y := R odd d+ (2*d+4)*N odd d
def t := R odd d+ (if odd then 16*d-30 else 8*d-14)*N odd d
def q := if odd then 4*d-120 else 4*d-56
def loss (two : Bool) (d : Int) := if two then 2*d+6 else 4
def C := if odd then (if two then 10*d+80 else 12*d+84)
         else (if two then 2*d+32 else 4*d+36)
def dec := if odd then 154*d-328 else 74*d-168
def a := N odd d-(dec odd d+C odd two d-2)
def B := N odd d-loss two d
def V := N odd d+(if odd then 14*d-38 else 6*d-22)
def U := if odd then 3*N odd d-160*d+324 else 3*N odd d-80*d+164

theorem data (h : 128 ≤ d) (div : 8 ∣ d) :
    Data two (N odd d) (R odd d) (x odd d) (a odd two d) (y odd d) (B odd two d) (t odd d)
      (N odd d-q odd d) (V odd d) (2*N odd d+C odd two d) (2*N odd d-(2*N odd d+C odd two d))
      (3*N odd d-dec odd d) (U odd d) := by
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
  refine ⟨rfl,hs.1,?_,?_,?_,?_,?_,?_,?_,grid _ ?_,grid _ ?_,grid _ ?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    cases odd <;> cases two <;>
      try simp only [x,y,t,a,B,V,q,loss,C,dec,U,R,if_true,Bool.false_eq_true,if_false,true_and,and_true]
  all_goals
    first | omega | skip
  all_goals
    simp only [N,if_true,Bool.false_eq_true,if_false,Int.add_mul,Int.mul_add,
      Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.one_mul,
      Int.mul_left_comm d 2,Int.mul_comm d 2,
      Int.mul_left_comm d 3,Int.mul_comm d 3,
      Int.mul_left_comm d 4,Int.mul_comm d 4,
      Int.mul_left_comm d 5,Int.mul_comm d 5,
      Int.mul_left_comm d 6,Int.mul_comm d 6,
      Int.mul_left_comm d 7,Int.mul_comm d 7,
      Int.mul_left_comm d 8,Int.mul_comm d 8,
      Int.mul_left_comm d 9,Int.mul_comm d 9,
      Int.mul_left_comm d 10,Int.mul_comm d 10,
      Int.mul_left_comm d 12,Int.mul_comm d 12,
      Int.mul_left_comm d 14,Int.mul_comm d 14,
      Int.mul_left_comm d 15,Int.mul_comm d 15,
      Int.mul_left_comm d 16,Int.mul_comm d 16,
      Int.mul_left_comm d 18,Int.mul_comm d 18,
      Int.mul_left_comm d 22,Int.mul_comm d 22,
      Int.mul_left_comm d 24,Int.mul_comm d 24,
      Int.mul_left_comm d 30,Int.mul_comm d 30,
      Int.mul_left_comm d 32,Int.mul_comm d 32,
      Int.mul_left_comm d 36,Int.mul_comm d 36,
      Int.mul_left_comm d 38,Int.mul_comm d 38,
      Int.mul_left_comm d 56,Int.mul_comm d 56,
      Int.mul_left_comm d 74,Int.mul_comm d 74,
      Int.mul_left_comm d 80,Int.mul_comm d 80,
      Int.mul_left_comm d 84,Int.mul_comm d 84,
      Int.mul_left_comm d 120,Int.mul_comm d 120,
      Int.mul_left_comm d 128,Int.mul_comm d 128,
      Int.mul_left_comm d 154,Int.mul_comm d 154,
      Int.mul_left_comm d 160,Int.mul_comm d 160,
      Int.mul_left_comm d 164,Int.mul_comm d 164,
      Int.mul_left_comm d 168,Int.mul_comm d 168,
      Int.mul_left_comm d 256,Int.mul_comm d 256,
      Int.mul_left_comm d 324,Int.mul_comm d 324,
      Int.mul_left_comm d 328,Int.mul_comm d 328]
    omega

theorem gap (h : 128 ≤ d) :
    d*(K two*(x odd d+a odd two d)-
      discrepancy (R odd d) (x odd d) (a odd two d) (y odd d) (B odd two d) (t odd d) (U odd d)) <
      32*(x odd d+a odd two d) := by
  have pos : 0 < d := by omega
  have b := Int.mul_pos pos pos
  have c := Int.mul_pos pos b
  have grow {u : Int} (p : 0 < u) : 128*u ≤ d*u :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have h₁ := grow pos; have h₂ := grow b; have h₃ := grow c
  cases odd <;> cases two <;>
    simp only [K,discrepancy,x,y,t,a,B,loss,C,dec,U,R,N,if_true,Bool.false_eq_true,if_false,
      Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.one_mul,
      Int.mul_left_comm d 2,Int.mul_comm d 2,
      Int.mul_left_comm d 3,Int.mul_comm d 3,
      Int.mul_left_comm d 4,Int.mul_comm d 4,
      Int.mul_left_comm d 5,Int.mul_comm d 5,
      Int.mul_left_comm d 6,Int.mul_comm d 6,
      Int.mul_left_comm d 7,Int.mul_comm d 7,
      Int.mul_left_comm d 8,Int.mul_comm d 8,
      Int.mul_left_comm d 9,Int.mul_comm d 9,
      Int.mul_left_comm d 10,Int.mul_comm d 10,
      Int.mul_left_comm d 12,Int.mul_comm d 12,
      Int.mul_left_comm d 14,Int.mul_comm d 14,
      Int.mul_left_comm d 15,Int.mul_comm d 15,
      Int.mul_left_comm d 16,Int.mul_comm d 16,
      Int.mul_left_comm d 18,Int.mul_comm d 18,
      Int.mul_left_comm d 22,Int.mul_comm d 22,
      Int.mul_left_comm d 24,Int.mul_comm d 24,
      Int.mul_left_comm d 30,Int.mul_comm d 30,
      Int.mul_left_comm d 32,Int.mul_comm d 32,
      Int.mul_left_comm d 36,Int.mul_comm d 36,
      Int.mul_left_comm d 38,Int.mul_comm d 38,
      Int.mul_left_comm d 56,Int.mul_comm d 56,
      Int.mul_left_comm d 74,Int.mul_comm d 74,
      Int.mul_left_comm d 80,Int.mul_comm d 80,
      Int.mul_left_comm d 84,Int.mul_comm d 84,
      Int.mul_left_comm d 120,Int.mul_comm d 120,
      Int.mul_left_comm d 128,Int.mul_comm d 128,
      Int.mul_left_comm d 154,Int.mul_comm d 154,
      Int.mul_left_comm d 160,Int.mul_comm d 160,
      Int.mul_left_comm d 164,Int.mul_comm d 164,
      Int.mul_left_comm d 168,Int.mul_comm d 168,
      Int.mul_left_comm d 256,Int.mul_comm d 256,
      Int.mul_left_comm d 324,Int.mul_comm d 324,
      Int.mul_left_comm d 328,Int.mul_comm d 328] <;> omega

#print axioms data
#print axioms gap
end Division.Short
