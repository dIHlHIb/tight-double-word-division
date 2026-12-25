import Estimate
namespace Division
open Binary
set_option linter.unusedVariables false
variable {G R X x y t i j k : Int}

theorem aboveMargin (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : y ≤ x)
    (a : x-G ≤ X) (x4 : R+4*G ≤ x)
    (h : (i ≤ 7 ∧ k ≤ 4*R+2*x+12*G) ∨
         (i ≤ 8 ∧ k ≤ 3*R+2*x+12*G) ∨
         (i ≤ 9 ∧ k ≤ 3*R+2*x+12*G ∧ 5*R+8*G ≤ 4*x)) (p : 0 ≤ k) :
    Margin G R X y i 2 k := by
  have f : i*R+4*(y+G)+k < 17*X := by
    cases h with
    | inl v =>
      have := scaleSum (show 0 ≤ R by omega) v.1
      rw [Int.mul_comm 7 R] at this; omega
    | inr v =>
      cases v with
      | inl v =>
        have := scaleSum (show 0 ≤ R by omega) v.1; omega
      | inr v =>
        have := scaleSum (show 0 ≤ R by omega) v.1; omega
  have a1 := Int.mul_lt_mul_of_pos_right f (show 0 < y by omega)
  have a2 := Int.mul_le_mul_of_nonneg_left l p
  unfold Margin; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem belowMargin (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : y ≤ 2*R)
    (a : 2*R-G ≤ 2*X)
    (h : (i=7 ∧ k=4*R+y+8*G) ∨ (i=9 ∧ k=3*R+y+8*G)) :
    Margin G R X y i 1 k := by
  have yp : 0 < y := by omega
  have b := Int.mul_nonneg (show 0 ≤ 2*R-y by omega) (show 0 ≤ y-R by omega)
  have c := Int.mul_le_mul_of_nonneg_left u (show 0 ≤ R by omega)
  have d := scaleSum (show 0 ≤ G by omega) l
  have e := Int.mul_lt_mul_of_pos_right (show 31*R+20*G < 34*X by omega) yp
  have f := Int.mul_pos (show 0 < R by omega) yp
  rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc 20,Int.mul_assoc 34] at e
  unfold Margin
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem aboveUnit (g : 0 < G) (n : 16*G ≤ R) (a : 2*R-G ≤ 2*X) :
    Margin G R X R 9 0 (4*R+12*G) := by
  have := Int.mul_lt_mul_of_pos_right (show 13*R+12*G < 17*X by omega) (show 0 < R by omega)
  unfold Margin; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem diagonal (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : y ≤ R+2*G)
    (a : 2*R-G ≤ 2*X) : Margin G R X y 6 2 (4*R+8*G) := by
  have b := Int.mul_lt_mul_of_pos_right
    (show 6*R+4*(y+G)+(4*R+8*G) < 17*X by omega) (show 0 < y by omega)
  have c := Int.mul_le_mul_of_nonneg_left l (show 0 ≤ 4*R+8*G by omega)
  unfold Margin; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem Hbound (r : 0 < R) (l : R ≤ y) (u : 2*y ≤ 3*R) :
    8*y*y*y + 4*R*R*y + 4*R*R*R ≤ 17*R*y*y := by
  have e := scaleSum (show 0 ≤ y by omega) u
  have eu := scaleSum (Int.le_of_lt r) u
  have v : 4*y*y-4*R*y-2*R*R ≤ R*R := by (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
  have b := scaleSum (show 0 ≤ y-R by omega) v
  have a := scaleSum (Int.le_of_lt (Int.mul_pos r r)) u
  have c := Int.mul_le_mul l l (Int.le_of_lt r) (by omega)
  have d := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt r)
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem belowHard (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : 2*y ≤ 3*R)
    (x0 : R ≤ x) (a : (x=R ∧ R < X ∧ 2*X ≥ 2*R+G) ∨ (R+2*G ≤ x ∧ x-G ≤ X))
    (t' : 2*(t*y-x*R) ≤ G*y) :
    Margin G R X y 7 2 (2*R+y+2*t+8*G) := by
  have r : 0 < R := by omega
  have yp : 0 < y := by omega
  have f := Hbound r l u
  have w := scaleSum (Int.le_of_lt r) t'
  have e := Int.mul_le_mul l l (Int.le_of_lt r) (by omega)
  have q := scaleSum (show 0 ≤ x-R by omega) e
  have d := scaleSum (Int.le_of_lt (Int.mul_pos g yp)) l
  have h := Int.mul_lt_mul_of_pos_right (show 16*R+17*R+4*(x-R)+26*G < 34*X by omega)
    (Int.mul_pos yp yp)
  unfold Margin
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt yp)
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
end Division
