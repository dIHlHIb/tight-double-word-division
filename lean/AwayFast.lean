import AwayGrid
namespace Division.Away
open Binary
variable {N x y : Int}
theorem residual (n : Prec N) (u : Word N x) (v : Word N y) :
    Word N (x+y-near N (x+y)) := by
  apply u.join v n
  · have := nearest n v (x+y); rw [show x+y-y = x by omega] at this; exact this
  · have := nearest n u (x+y); rw [show x+y-x = y by omega] at this; exact this
  · intro t p a b
    have w := Int.dvd_add a b
    -- Only the power-of-two part is needed.
    exact Int.dvd_sub w (round_grid n (by assumption) w)

theorem pair_pos (n : Prec N) (u : Word N x) (v : Word N y) (h : mag y ≤ x) :
    (pair N x y).1 + (pair N x y).2 = x+y := by
  let z := near N (x+y)
  have l := bounds y
  have a : 0 ≤ z := le_near n (Word.zero n) (by omega : 0 ≤ x+y)
  have b : z ≤ 2*x := near_le n u.twice (by omega : x+y ≤ 2*x)
  have t : Word N (z-x) := by
    by_cases k : 2*z ≥ x
    · exact (rounded n (x+y)).join u n
        (by change mag (z-x) ≤ mag z; unfold mag; omega)
        (by unfold mag; omega) (fun _ _ c d => Int.dvd_sub c d)
    have r : 2*(x+y) ≤ x := by
      by_cases e : mag x ≤ N
      · have f : Word N (x+y) := ⟨1,Pow.one,Int.one_dvd _,by
          have q := nearest n u (x+y)
          change mag (x+y-z) ≤ _ at q
          have j := bounds (x+y-z)
          rw [show x+y-x=y by omega] at q
          by_cases s : x+y ≥ x
          · have := le_near n u s; change x ≤ z at this; omega
          unfold mag at *; omega⟩
        have : z = x+y := fix n f
        omega
      have g := u.grid n Pow.one.twice (by omega)
      rw [Int.mul_one] at g
      obtain ⟨m,rfl⟩ := g
      have w : Word N m := by
        obtain ⟨d,p,i,j⟩ := u
        cases p.cases Pow.one with
        | inl f => have := Int.le_of_dvd (by decide : (0:Int)<1) f
                   have := p.pos
                   rw [show d = 1 by omega,Int.mul_one] at j; omega
        | inr f =>
          obtain ⟨_,_⟩ := f
          obtain ⟨k,eq⟩ := p
          cases k with
          | zero => change d = 1 at eq; rw [eq,Int.mul_one] at j; omega
          | succ k =>
            let c : Int := ↑(2^k:Nat)
            have de : d = 2*c := by rw [eq,Nat.pow_succ,Int.natCast_mul]; unfold c; omega
            rw [de,Int.mul_left_comm] at j
            obtain ⟨w,rw⟩ := i
            rw [de,Int.mul_assoc] at rw
            exact ⟨c,⟨k,rfl⟩,⟨w,by omega⟩,by unfold mag at *; omega⟩
      by_cases j : m ≤ 2*m+y
      · have : m ≤ z := le_near n w j; omega
      omega
    have f := u.join v n (z:=x+y) (by unfold mag; omega) (by unfold mag; omega)
        (fun _ _ c d => Int.dvd_add c d)
    rw [show z-x = y by have : z = x+y := fix n f; omega]
    exact v
  change z+near N (y-near N (z-x)) = x+y
  rw [fix n t,show y-(z-x) = x+y-z by omega]
  have j : Word N (x+y-z) := residual n u v
  rw [fix n j]
  omega

theorem pair_neg (n : Prec N) (x y : Int) :
    pair N (-x) (-y) = (-(pair N x y).1, -(pair N x y).2) := by
  unfold pair
  dsimp only
  rw [show -x + -y = -(x+y) by omega, near_neg n,
      show -near N (x+y) - -x = -(near N (x+y)-x) by omega, near_neg n,
      show -y - -near N (near N (x+y)-x) = -(y-near N (near N (x+y)-x)) by omega,near_neg n]
theorem pair_sum (n : Prec N) (u : Word N x) (v : Word N y) (h : mag y ≤ mag x) :
    (pair N x y).1 + (pair N x y).2 = x+y := by
  have := bounds x
  by_cases a : x ≥ 0
  · exact pair_pos n u v (by omega)
  · have k := pair_pos n u.neg v.neg (by unfold mag at *; omega)
    rw [pair_neg n] at k
    dsimp only at k; omega

#print axioms pair_sum
end Division.Away
