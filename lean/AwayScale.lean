import AwayUpper
namespace Division.Away
open Binary
variable {N x y d B T : Int}

theorem change (bp : 0 < B) (dp : 0 < d) (x : Int) :
    round (B*d) (B*x) = B*round d x := by
  have h := (cell (Int.mul_pos bp dp) (B*x)).unique (Int.mul_pos bp dp) (Units.cell_mul (cell dp x) bp)
  have sign : B*x < 0 ↔ x < 0 := by
    conv => lhs; rw [← Int.mul_zero B]
    exact ⟨fun h => Int.lt_of_mul_lt_mul_left h (Int.le_of_lt bp), fun h => Int.mul_lt_mul_of_pos_left h bp⟩
  unfold round
  rw [h,←Int.mul_sub,Units.mag_left bp,Int.mul_left_comm 2]
  simp only [sign,show (B*(2*mag (x-quant d x))=B*d) ↔ 2*mag (x-quant d x)=d from
    ⟨Int.eq_of_mul_eq_mul_left (Int.ne_of_gt bp),congrArg (B*·)⟩]
  split
  · rename_i eq
    have t : B*d/2 = B*(d/2) := by
      rw [← eq,Int.mul_left_comm B 2,Int.mul_ediv_cancel_left _ (by decide : (2:Int) ≠ 0),
        Int.mul_ediv_cancel_left _ (by decide : (2:Int) ≠ 0)]
    rw [t]; split <;> simp only [Int.mul_add,Int.mul_sub]
  rfl

theorem round_mul (n : Prec N) (p : Pow B) (x : Int) : near N (B*x) = B*near N x := by
  obtain ⟨f,l,u,_⟩ := spec n x
  rcases u with eq|a
  · rw [eq,Int.mul_one] at l
    have w : Word N x := ⟨1,Pow.one,Int.one_dvd _,by omega⟩
    rw [fix n w,fix n (Units.word_mul p w)]
  have eq : step N (mag (B*x)) = B*step N (mag x) := by
    apply gapDiv n.pos (p.mul f)
    · rw [Units.mag_left p.pos,Int.mul_left_comm N,Int.mul_left_comm 2]
      exact Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt p.pos)
    rw [Units.mag_left p.pos,Int.mul_left_comm N]
    exact Int.mul_lt_mul_of_pos_left l p.pos
  unfold near; rw [eq,change p.pos f.pos]

theorem pair_mul (n : Prec N) (p : Pow B) (x y : Int) :
    pair N (B*x) (B*y) = (B*(pair N x y).1,B*(pair N x y).2) := by
  simp only [pair,← Int.mul_add,← Int.mul_sub,round_mul n p]

theorem valid_mul (n : Prec N) (p : Pow B) (v : valid N x y) : valid N (B*x) (B*y) := by
  refine ⟨Units.word_mul p v.1,Units.word_mul p v.2.1,?_⟩
  rw [← Int.mul_add,round_mul n p,v.2.2]

theorem div_exact (n : Prec N) (yp : 0 < y) (x : Int) :
    div N x y*y = round (step (N*y) (mag x)*y) x := by
  have c := on_grid (Int.mul_pos (div_grid (x:=x) n yp).1.pos yp) x
  exact Int.ediv_mul_cancel (Int.dvd_trans (times ..) c.1)

theorem div_neg (n : Prec N) (yp : 0 < y) (x : Int) : div N (-x) y = -div N x y := by
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt yp)
  rw [Int.neg_mul,div_exact n yp,div_exact n yp,Units.mag_neg]
  exact round_neg (Int.mul_pos (div_grid (x:=x) n yp).1.pos yp) _

theorem div_mul (n : Prec N) (bp : 0 < B) (tp : Pow T) (yp : 0 < y)
    (ok : x = 0 ∨ N*y ≤ mag x) :
    div N (B*(T*x)) (B*y) = T*div N x y := by
  have byp := Int.mul_pos bp yp
  rcases ok with e|h
  · have zero (z : Int) (zp : 0 < z) : div N 0 z = 0 := by
      have m := div_neg n zp 0
      rw [Int.neg_zero] at m; omega
    rw [e,Int.mul_zero,Int.mul_zero,zero _ byp,zero _ yp,Int.mul_zero]
  obtain ⟨f,l,u,_⟩ := div_grid (x:=x) n yp
  let a := step (N*y) (mag x)
  have lo : N*y*a ≤ 2*mag x := by
    rcases u with eq|a'
    · change a = 1 at eq; rw [eq,Int.mul_one]; have := (bounds x).1; omega
    exact a'
  have eq : N*(B*y)*(T*a) = B*T*(N*y*a) := by ac_rfl
  have m : mag (B*(T*x)) = B*T*mag x := by rw [Units.mag_left bp,Units.mag_left tp.pos,Int.mul_assoc]
  have pt := Int.mul_pos bp tp.pos
  have sp : step (N*(B*y)) (mag (B*(T*x))) = T*a := by
    apply gapDiv (Int.mul_pos n.pos byp) (tp.mul f)
    · rw [eq,m,Int.mul_left_comm 2]
      exact Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt pt)
    rw [eq,m]; exact Int.mul_lt_mul_of_pos_left l pt
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt byp)
  rw [div_exact n byp,sp,show T*a*(B*y) = B*T*(a*y) by ac_rfl,
    show T*div N x y*(B*y) = B*T*(div N x y*y) by ac_rfl,div_exact n yp,
    ← Int.mul_assoc B T,change pt (Int.mul_pos f.pos yp)]

#print axioms div_mul
end Division.Away
