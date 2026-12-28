import Odd
namespace Division
open Binary
set_option maxHeartbeats 600000
namespace Odd
private theorem threshold {A B d : Int} (pb : 0 < B) (lt : 2*A < 17*B)
    (h : 128 ≤ d) (big : 64*B ≤ d) (xp : 0 < X d) :
    A*X d < B*difference d := by
  have v := Int.mul_lt_mul_of_pos_left (gap d h) pb
  rw [Int.mul_left_comm B d,Int.mul_sub,Int.mul_left_comm B 17,Int.mul_left_comm B 2,
    Int.mul_left_comm B 64] at v
  have u := Int.mul_le_mul_of_nonneg_right big (Int.le_of_lt xp)
  rw [Int.mul_assoc] at u
  have g := Int.lt_of_mul_lt_mul_left (show d*(17*(B*X d)-2*(B*difference d)) < d*X d
    by omega) (by omega : 0 ≤ d)
  have m := Int.mul_le_mul_of_nonneg_right (show 2*A+1 ≤ 17*B by omega) (Int.le_of_lt xp)
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc,Int.mul_assoc] at m
  omega

theorem familyLower (A B : Int) (pb : 0 < B) (lt : 2*A < 17*B)
    (k : Nat) (hk : 7 ≤ k) (big : 64*B ≤ radix k) :
    let d := radix k
    Beats A B (k+k+3) (highX d) (lowX d) (highY d) (-lowY d) := by
  let d := radix k
  have h : 128 ≤ d := radix_ge (k:=7) hk
  have div : 8 ∣ d := (pow_radix 3).dvd (pow_radix k) (by change 8 ≤ d; omega)
  have scale : radix (k+k+3)=size d := by
    unfold size d radix; rw [Nat.pow_add, Nat.pow_add, Int.ofNat_mul, Int.ofNat_mul]
    change (↑(2^k:Nat):Int)*↑(2^k:Nat)*8=_
    rw [Int.mul_comm _ 8]
  have n := (scales (k+k+3) 0 (by omega)).n
  have p := pow_radix (k+k+3)
  rw [scale] at n p
  have c := cells d h div
  obtain ⟨u,v,f,eq,_,_,_,out⟩ := c.trace n p
  have xl := c.xl; have xu := c.xu; have yl := c.yl; have yu := c.yu
  have pos := n.pos; have r := Int.mul_pos pos pos
  change 0 < unit d at r
  have xp : 0 < X d := by have := c.low; unfold X; omega
  have th := threshold pb lt h big xp
  change Beats A B (k+k+3) (highX d) (lowX d) (highY d) (-lowY d)
  unfold Beats; rw [scale]
  let q := run false (size d) (unit d) (highX d) (lowX d) (highY d) (-lowY d)
  change q.z+q.w=(trialQ d+corrQ d)*unit d at out
  change unit d ≤ highX d ∧ highX d < 2*unit d ∧ unit d ≤ highY d ∧ highY d < 2*unit d ∧ _
  refine ⟨by omega,by omega,by omega,by omega,u,v,f,eq,?_⟩
  change A*(X d*(unit d*unit d)) < B*(unit d*mag ((q.z+q.w)*(highY d + -lowY d)-
    X d*(unit d*unit d)))
  rw [out,Int.mul_right_comm (trialQ d+corrQ d),←Int.mul_assoc (X d),
      ←Int.sub_mul,show (trialQ d+corrQ d)*(highY d + -lowY d)-X d*unit d =
        -difference d by unfold difference; omega]
  have t := Int.mul_lt_mul_of_pos_right th (Int.mul_pos r r)
  have bound := (bounds (-difference d*unit d)).2.1
  rw [Int.neg_mul] at bound
  have b' := Int.mul_le_mul_of_nonneg_left
    (show difference d*unit d ≤ mag (-(difference d*unit d)) by omega)
    (Int.le_of_lt (Int.mul_pos pb r))
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_left_comm (unit d) (difference d)] at b'
  rw [Int.mul_assoc A,Int.mul_assoc B] at t
  rw [Int.neg_mul,Int.mul_assoc (X d)]
  exact Int.lt_of_lt_of_le t b'


#print axioms familyLower
end Odd

theorem all_precisions (A B : Int) (pb : 0 < B) (lt : 2*A < 17*B) :
    ∃ P, ∀ p : Nat, P ≤ p → ∃ x a y b, Beats A B p x a y b := by
  let K := (64*B).toNat+7
  refine ⟨2*K+2,fun p hp => ?_⟩
  let k := (p-2)/2
  have large : K ≤ k := by unfold k; omega
  have h : 7 ≤ k := by unfold K at large; omega
  have big : 64*B ≤ radix k := by
    have := Nat.lt_two_pow_self (n:=k)
    unfold radix; unfold K at large; omega
  have cases : p = k+k+2 ∨ p = k+k+3 := by unfold k; omega
  rcases cases with e|e
  · rw [e]; exact ⟨_,_,_,_,familyLower A B pb lt k h big⟩
  · rw [e]; exact ⟨_,_,_,_,Odd.familyLower A B pb lt k h big⟩

theorem fullLimit : FullLimit := ⟨upper,all_precisions⟩
#print axioms all_precisions
#print axioms fullLimit
end Division
