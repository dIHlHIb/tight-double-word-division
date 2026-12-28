import ShortEstimate
namespace Division.Short
variable {G R X x y i j k : Int} {two : Bool}

theorem linear (p : 0 < y) (l : k*R ≤ j*y)
    (b : i+4*(y+G)+j < 2*K two*X) : Enough two G R X y i (4*y) k := by
  have t := Int.mul_lt_mul_of_pos_right b p
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 4,Int.mul_comm (y+G) y,←Int.mul_assoc 4] at t
  unfold Enough; omega

theorem upperSide (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : y < x)
    (a : x-G ≤ X) (x4 : R+4*G ≤ x)
    (h : (i+k ≤ 10*R+2*smallCost two R+2*y+2*x+12*G) ∨
      (3*R ≤ 2*x ∧ i+k ≤ 18*R+2*smallCost two R)) (p : 0 ≤ k) :
    Enough two G R X y i (4*y) k := by
  apply linear (by omega) (Int.mul_le_mul_of_nonneg_left l p)
  cases two <;> simp only [K,smallCost,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem unitSide (g : 0 < G) (l : 0 < R) (a : R+G ≤ X) :
    Enough two G R X R (8*R) (4*R) (6*R) := by
  apply linear l (Int.le_refl _)
  cases two <;> simp only [K,if_true,Bool.false_eq_true,if_false] <;> omega

theorem easy (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : y ≤ 2*R) (a : 2*R-G ≤ 2*X) :
    Enough two G R X y (8*R+smallCost two R) (2*y) (4*y) := by
  have h : 8*R+smallCost two R+2*(y+G)+4*R < 2*K two*X := by
    cases two <;> simp only [K,smallCost,if_true,Bool.false_eq_true,if_false] <;> omega
  have m := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
  rw [Int.add_mul,Int.add_mul (8*R+_),Int.mul_assoc 2,Int.mul_comm (y+G) y,←Int.mul_assoc 2,Int.mul_right_comm 4] at m
  unfold Enough; exact m

theorem hard (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : 2*y ≤ 3*R) (a : 2*R-G ≤ 2*X) :
    Enough two G R X y (7*R+smallCost two R) (4*y) (6*R) := by
  have h : 7*R+smallCost two R+10*R+4*G < 2*K two*X := by
    cases two <;> simp only [K,smallCost,if_true,Bool.false_eq_true,if_false] <;> omega
  have m := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
  have z := Int.mul_nonneg (show 0 ≤ 3*R-2*y by omega) (show 0 ≤ y-R by omega)
  rw [Int.add_mul,Int.add_mul (7*R+_),Int.mul_assoc 10,Int.mul_right_comm 4,Int.mul_assoc 4] at m
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc 3,Int.mul_assoc 3,
    Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_comm y R] at z
  unfold Enough
  rw [Int.mul_add (4*y),Int.mul_assoc 4,Int.mul_assoc 4,Int.mul_assoc 6]; omega

theorem smallTail (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : 4*y ≤ 5*R) (a : 2*R-G ≤ 2*X) :
    Enough two G R X y (8*R+smallCost two R) (4*y) (3*R+y+9*G) := by
  have h : 2*(8*R+smallCost two R)+17*R+26*G < 2*(2*K two*X) := by
    cases two <;> simp only [K,smallCost,if_true,Bool.false_eq_true,if_false] <;> omega
  have m := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
  have z := Int.mul_nonneg (show 0 ≤ 5*R-4*y by omega) (show 0 ≤ y-R by omega)
  have t := Int.mul_le_mul_of_nonneg_right u (show 0 ≤ R by omega)
  have d := Int.mul_le_mul_of_nonneg_right l (show 0 ≤ G by omega)
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 17,Int.mul_right_comm 26,Int.mul_assoc 26,Int.mul_assoc 2] at m
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc 5,Int.mul_assoc 5,
    Int.mul_assoc 4,Int.mul_assoc 4,Int.mul_comm y R] at z
  rw [Int.mul_assoc 4,Int.mul_assoc 5,Int.mul_comm y R] at t
  unfold Enough
  rw [Int.mul_add (4*y),Int.add_mul (3*R+y),Int.add_mul (3*R),Int.mul_assoc 4,Int.mul_assoc 4,
    Int.mul_assoc 3,Int.mul_assoc 9,Int.mul_comm y R,Int.mul_comm G R]
  have := Int.mul_pos (show 0 < R by omega) (show 0 < y by omega)
  omega
#print axioms upperSide
#print axioms hard
#print axioms smallTail
end Division.Short
