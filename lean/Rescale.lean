import Coordinates
/-! Exact changes of binary unit, including the parity condition at a tie. -/
namespace Division
open Binary
namespace Units
variable {N x y z d B T : Int}

theorem mag_left (p : 0 < B) (x : Int) : mag (B*x) = B*mag x := by
  rw [Int.mul_comm B x,magMul x (Int.le_of_lt p),Int.mul_comm]

theorem cell_mul (h : Cell d x z) (p : 0 < B) : Cell (B*d) (B*x) (B*z) := by
  have mul {a b : Int} (e : a ∣ b) : B*a ∣ B*b := by
    obtain ⟨l,rfl⟩ := e
    exact ⟨l,by rw [Int.mul_assoc]⟩
  refine ⟨mul h.1,?_⟩
  rw [← Int.mul_sub,mag_left p,Int.mul_left_comm 2]
  rcases h.2 with a|⟨a,b⟩
  · exact .inl (Int.mul_lt_mul_of_pos_left a p)
  · right; rw [a,Int.mul_left_comm 2]; exact ⟨rfl,mul b⟩

theorem word_mul (p : Pow B) (h : Word N x) : Word N (B*x) := by
  obtain ⟨d,f,⟨l,g⟩,u⟩ := h
  refine ⟨B*d,p.mul f,⟨l,by rw [g,Int.mul_assoc]⟩,?_⟩
  rw [mag_left p.pos,Int.mul_left_comm N]
  exact Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt p.pos)

theorem round_mul (n : Prec N) (p : Pow B) (x : Int) : rn N (B*x) = B*rn N x := by
  obtain ⟨f,l,u,c⟩ := spec n x
  rcases u with eq|a
  · rw [eq,Int.mul_one] at l
    have w : Word N x := ⟨1,Pow.one,Int.one_dvd _,by omega⟩
    rw [w.fix n,(word_mul p w).fix n]
  apply at_cell n (p.mul f) _ _ (cell_mul c p.pos)
  · rw [mag_left p.pos,Int.mul_left_comm N,Int.mul_left_comm 2]
    exact Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt p.pos)
  rw [mag_left p.pos,Int.mul_left_comm N]
  exact Int.mul_lt_mul_of_pos_left l p.pos

theorem fast_mul (n : Prec N) (p : Pow B) (x y : Int) :
    fast N (B*x) (B*y) = (B*(fast N x y).1,B*(fast N x y).2) := by
  simp only [fast,← Int.mul_add,← Int.mul_sub,round_mul n p]

theorem valid_mul (n : Prec N) (p : Pow B) (v : valid N x y) : valid N (B*x) (B*y) := by
  refine ⟨word_mul p v.1,word_mul p v.2.1,?_⟩
  rw [← Int.mul_add,round_mul n p,v.2.2]

theorem divide_mul (n : Prec N) (bp : 0 < B) (tp : Pow T) (yp : 0 < y)
    (ok : x = 0 ∨ N*y ≤ mag x) :
    divide N (B*(T*x)) (B*y) = T*divide N x y := by
  have byp := Int.mul_pos bp yp
  rcases ok with e|h
  · have zero (z : Int) (zp : 0 < z) : divide N 0 z = 0 := by
      have pos := Int.mul_pos (spacing (Int.mul_pos n.pos zp) (Int.le_refl 0)).1.pos zp
      simp [divide,quant,mag,pos]
    rw [e,Int.mul_zero,Int.mul_zero,zero _ byp,zero _ yp,Int.mul_zero]
  obtain ⟨f,l,u,c⟩ := divide_cell (x:=x) n yp
  let a := step (N*y) (mag x)
  have lo : N*y*a ≤ 2*mag x := by
    rcases u with eq|a'
    · change a = 1 at eq; rw [eq,Int.mul_one]; have := (bounds x).1; omega
    exact a'
  have eq : N*(B*y)*(T*a) = B*T*(N*y*a) := by ac_rfl
  have m : mag (B*(T*x)) = B*T*mag x := by rw [mag_left bp,mag_left tp.pos,Int.mul_assoc]
  have pt := Int.mul_pos bp tp.pos
  have sp : step (N*(B*y)) (mag (B*(T*x))) = T*a := by
    apply gapDiv (Int.mul_pos n.pos byp) (tp.mul f)
    · rw [eq,m,Int.mul_left_comm 2]
      exact Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt pt)
    rw [eq,m]; exact Int.mul_lt_mul_of_pos_left l pt
  have g := (divide_cell (x:=B*(T*x)) n byp).2.2.2
  rw [sp] at g
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt byp)
  apply g.unique (Int.mul_pos (tp.mul f).pos byp)
  rw [show T*a*(B*y) = B*T*(a*y) by ac_rfl,
    show T*divide N x y*(B*y) = B*T*(divide N x y*y) by ac_rfl,← Int.mul_assoc B T]
  exact cell_mul c pt

theorem divide_neg (n : Prec N) (yp : 0 < y) (x : Int) : divide N (-x) y = -divide N x y := by
  have h := (divide_cell (x:=-x) n yp).2.2.2
  have f := (divide_cell (x:=x) n yp).1
  have c := (divide_cell (x:=x) n yp).2.2.2
  rw [show mag (-x) = mag x by unfold mag; omega] at h
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt yp)
  apply h.unique (Int.mul_pos f.pos yp)
  rw [Int.neg_mul]
  refine ⟨Int.dvd_neg.mpr c.1,?_⟩
  rw [show mag (-x - -(divide N x y*y)) = mag (x-divide N x y*y) by unfold mag; omega,Int.dvd_neg]
  exact c.2

#print axioms divide_mul
#print axioms round_mul
end Units
end Division
