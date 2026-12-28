import Away
import Uniform
namespace Division.Away
open Binary
variable {N x y d : Int}

def Grid (d x z : Int) := d ∣ z ∧ 2*mag (x-z) ≤ d

theorem on_grid (p : 0 < d) (x : Int) : Grid d x (round d x) := by
  have c := cell p x
  unfold round
  split
  · rename_i e
    have h := bounds (x-quant d x)
    have l := Int.dvd_sub c.1 (Int.dvd_refl d)
    have u := Int.dvd_add c.1 (Int.dvd_refl d)
    split
    · refine ⟨?_,by unfold mag; omega⟩
      rcases (show x-d/2=quant d x ∨ x-d/2=quant d x-d by omega) with h|h
      · rw [h]; exact c.1
      · rw [h]; exact l
    · refine ⟨?_,by unfold mag; omega⟩
      rcases (show x+d/2=quant d x ∨ x+d/2=quant d x+d by omega) with h|h
      · rw [h]; exact c.1
      · rw [h]; exact u
  · exact ⟨c.1,by have := c.2; omega⟩

theorem spec (n : Prec N) (x : Int) :
    let a := step N (mag x)
    Pow a ∧ mag x < N*a ∧ (a=1 ∨ N*a ≤ 2*mag x) ∧ Grid a x (near N x) := by
  obtain ⟨p,u,b,_⟩ := Binary.spec n x
  exact ⟨p,u,b,on_grid p.pos _⟩

theorem div_grid (n : Prec N) (p : 0 < y) :
    let d := step (N*y) (mag x)
    Pow d ∧ mag x < N*y*d ∧ (d=1 ∨ N*y*d ≤ 2*mag x) ∧
      Grid (d*y) x (div N x y * y) := by
  obtain ⟨h,u,l⟩ := spacing (Int.mul_pos n.pos p) (bounds x).1
  have c := on_grid (Int.mul_pos h.pos p) x
  have f := Int.ediv_mul_cancel (Int.dvd_trans (times ..) c.1)
  refine ⟨h,u,l,?_⟩
  unfold div; rw [f]; exact c

theorem round_neg (p : 0 < d) (x : Int) : round d (-x) = -round d x := by
  have e : quant d (-x) = -quant d x := by
    apply (cell p (-x)).unique p
    refine ⟨Int.dvd_neg.mpr (cell p x).1,?_⟩
    rw [show mag (-x - -quant d x)=mag (x-quant d x) by unfold mag; omega,Int.dvd_neg]
    exact (cell p x).2
  unfold round
  rw [e,show mag (-x - -quant d x)=mag (x-quant d x) by unfold mag; omega]
  by_cases k : x=0
  · subst x
    have : quant d 0 = 0 := (cell p 0).unique p ⟨Int.dvd_zero d,.inl (by unfold mag; omega)⟩
    rw [this]; unfold mag; split <;> omega
  split
  · split <;> split <;> omega
  · rfl

theorem near_neg (n : Prec N) (x : Int) : near N (-x) = -near N x := by
  unfold near; rw [Units.mag_neg]; exact round_neg (spec n x).1.pos x

theorem error (n : Prec N) (p : Pow d) (h : mag x ≤ N*d) :
    2*mag (x-near N x) ≤ d := by
  obtain ⟨q,_,l,_,k⟩ := spec n x
  by_cases f : mag x = N*d
  · have u := bounds x
    have w : Word N x := by
      refine ⟨d,p,?_,h⟩
      cases u.2.2.2 with
      | inl z => rw [← z, f]; exact times ..
      | inr z => rw [← Int.dvd_neg,z.symm,f]; exact times ..
    rw [fix n w]; have := bounds (x-x); have := p.pos; omega
  cases q.cases p with
  | inl v => have := Int.le_of_dvd p.pos v; omega
  | inr v =>
    have u := Int.le_of_dvd q.pos v
    have := p.pos
    have j := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt n.pos)
    rw [Int.mul_left_comm] at j
    omega

theorem round_grid (n : Prec N) (p : Pow d) (h : d ∣ x) : d ∣ near N x := by
  obtain ⟨q,u,_,c⟩ := spec n x
  cases p.cases q with
  | inl v => exact Int.dvd_trans v c.1
  | inr v =>
    have t := Int.le_of_dvd p.pos v
    have := Int.mul_le_mul_of_nonneg_left (show step N (mag x) ≤ d by have := q.pos; omega)
        (Int.le_of_lt n.pos)
    rw [fix n ⟨d,p,h,by omega⟩]
    exact h

theorem grid_le {z} (h : Grid d x y) (v : d ∣ z) (k : x ≤ z) : y ≤ z := by
  obtain ⟨u,w⟩ := h
  have := bounds (x-y)
  by_cases f : y > z
  · have := Int.le_of_dvd (show 0 < y-z by omega) (Int.dvd_sub u v); omega
  omega
theorem grid_ge {z} (h : Grid d x y) (v : d ∣ z) (k : z ≤ x) : z ≤ y := by
  obtain ⟨u,w⟩ := h
  have := bounds (x-y)
  by_cases f : y < z
  · have := Int.le_of_dvd (show 0 < z-y by omega) (Int.dvd_sub v u); omega
  omega

theorem rounded (n : Prec N) (x : Int) : Word N (near N x) := by
  obtain ⟨q,u,_,c⟩ := spec n x
  refine ⟨_,q,c.1,?_⟩
  have := bounds x
  have a := grid_le c (times (step N (mag x)) N) (by omega)
  have b := grid_ge c (Int.dvd_neg.mpr (times (step N (mag x)) N)) (by omega)
  have := bounds (near N x); omega

theorem near_le (n : Prec N) (w : Word N y) (h : x ≤ y) : near N x ≤ y := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  have := grid_le (spec n x).2.2.2 u (by omega)
  omega
theorem le_near (n : Prec N) (w : Word N y) (h : y ≤ x) : y ≤ near N x := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  have := grid_ge (spec n x).2.2.2 u (by omega)
  omega
theorem nearest (n : Prec N) (w : Word N y) (x : Int) :
    mag (x-near N x) ≤ mag (x-y) := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  obtain ⟨g,k⟩ := (spec n x).2.2.2
  have l := bounds (x-y)
  have j := bounds (x-near N x)
  by_cases f : mag (x-near N x) ≤ mag (x-y)
  · exact f
  have := small (Int.dvd_sub u g) (by omega) (by omega)
  omega

theorem mag_near (n : Prec N) (x : Int) : mag (near N x) = near N (mag x) := by
  have a := bounds (near N x)
  have b := bounds x
  by_cases k : 0 ≤ x
  · rw [show mag x = x by omega]; have := le_near n (Word.zero n) k; omega
  · rw [show mag x = -x by omega,near_neg n]
    have := near_le n (Word.zero n) (show x ≤ 0 by omega); omega

theorem bound (n : Prec N) (p : Pow a) (v : N*a = b) {x : Int} (h : mag x ≤ b) :
    2*mag (x-near N x) ≤ a ∧ mag (near N x) ≤ b := by
  refine ⟨error n p (by omega),?_⟩
  rw [mag_near n]
  apply near_le n _ h
  rw [← v]
  exact ⟨a,p,times .., by have := Int.mul_pos n.pos p.pos; unfold mag; omega⟩

theorem low (n : Prec N) (p : Pow a) (v : N*a = b) {x t : Int}
    (r : near N (x+t) = x) (h : mag x < b) : 2*mag t ≤ a := by
  have w : Word N b := by
    rw [← v]
    exact ⟨a,p,times ..,by have := Int.mul_pos n.pos p.pos; unfold mag; omega⟩
  have j := bounds x
  have z : mag (x+t) ≤ b := by
    by_cases l : b ≤ x+t
    · have := le_near n w l; omega
    by_cases k : x+t ≤ -b
    · have := near_le n w.neg k; omega
    unfold mag; omega
  have f := (bound n p v z).1
  rw [r,show x+t-x=t by omega] at f
  exact f

#print axioms nearest
end Division.Away
