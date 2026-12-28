import AwayLast
namespace Division.Away
open Binary
set_option maxHeartbeats 900000
variable {N T G U O X C c v t h l : Int}

/-- If rounding the updated residual costs more than half a unit of
second order and the rounded low product is small, the product stays
within two first-order units of X and its leading word is at least O. -/
theorem sparse (s : Scale N T G U O) (n : 16 ≤ N)
    (xl : O ≤ X) (gx : 2*U ∣ X)
    (cl : O-U ≤ C) (cx : mag (X-C) < 2*U)
    (ce : mag (C-c) ≤ U) (wc : Word N c) (wt : Word N t)
    (rc : near N C = c) (rt : near N (c+v) = t)
    (sum : h+l=t+near N (C+v-t)) (rh : near N (h+l) = h)
    (fe : mag (C+v-t) ≤ 2*U)
    (vb : mag v < U) (far : U < mag (C+v-t)) :
    mag (X-(h+l)) ≤ 2*U ∧ O ≤ h := by
  have z := s.large n
  have r := bounds (X-C); have b := bounds v; have e := rng ce
  have f := bounds (C+v-t)
  have w : Word N O := ⟨_,s.pu,base s.do',by rw [s.uo]; unfold mag; omega⟩
  have lowWord : Word N (O-U) :=
    ⟨_,s.pu,Int.dvd_sub (base s.do') (Int.dvd_refl _),by rw [s.uo]; unfold mag; omega⟩
  have c0 := le_near s.n lowWord cl; rw [rc] at c0
  have branch : O ≤ C ∨ 0 ≤ v := by
    by_cases k : O ≤ C
    · exact .inl k
    right
    by_cases j : 0 ≤ v
    · exact j
    have c1 := near_le s.n w (show C ≤ O by omega); rw [rc] at c1
    have a := (bound s.n s.pu s.uo (x:=C) (by unfold mag; omega)).1
    have d := (bound s.n s.pu s.uo (x:=c+v) (by unfold mag; omega)).1
    rw [rc] at a; rw [rt] at d
    have := bounds (C-c); have := bounds (c+v-t); omega
  have tl : O-U ≤ t := by
    rw [←rt]; apply le_near s.n lowWord
    rcases branch with k|k
    · have := le_near s.n w k; omega
    omega
  have cc := wc.grid s.n s.pu (by rw [s.uo]; unfold mag; omega)
  have tc := wt.grid s.n s.pu (by rw [s.uo]; unfold mag; omega)
  have ci := Int.dvd_sub cc (base gx)
  have cx' : -2*U ≤ c-X ∧ c-X ≤ 2*U := by
    by_cases k : c-X > 2*U
    · have := Int.le_of_dvd (show 0 < c-X-2*U by omega) (Int.dvd_sub ci (times U 2)); omega
    by_cases k : c-X < -(2*U)
    · have := Int.le_of_dvd (show 0 < -(c-X)-2*U by omega) (Int.dvd_sub (Int.dvd_neg.mpr ci) (times U 2)); omega
    omega
  have m := nearest s.n wc (c+v)
  rw [rt,show c+v-c=v by omega] at m
  have := bounds (c+v-t)
  have u : -U ≤ t-c ∧ t-c ≤ U := by
    have i := Int.dvd_sub tc cc
    by_cases k : t-c > U
    · have := Int.le_of_dvd (show 0 < t-c-U by omega) (Int.dvd_sub i (Int.dvd_refl U)); omega
    by_cases k : t-c < -U
    · have := Int.le_of_dvd (show 0 < -(t-c)-U by omega) (Int.dvd_sub (Int.dvd_neg.mpr i) (Int.dvd_refl U)); omega
    omega
  have wu : Word N U := ⟨_,s.pg,base s.du,by rw [s.gu]; unfold mag; omega⟩
  have nr := (bound s.n s.pg.twice (scale_mul 2 s.gu) fe).2
  have rr := rng nr
  have dir : (U < C+v-t ∧ U ≤ near N (C+v-t)) ∨
      (C+v-t < -U ∧ near N (C+v-t) ≤ -U) := by
    by_cases k : U < C+v-t
    · exact .inl ⟨k,le_near s.n wu (by omega)⟩
    exact .inr ⟨by omega,near_le s.n wu.neg (by omega)⟩
  have sep : t=O-U ∨ t=O ∨ O+2*U ≤ t := by
    have og := dc (by decide : (2:Int) ∣ 8) s.do'
    by_cases k : t < O
    · have := Int.le_of_dvd (show 0 < O-t by omega) (Int.dvd_sub (base og) tc); omega
    by_cases eq : t=O
    · omega
    have tg := wt.grid s.n s.pu.twice (by rw [scale_mul 2 s.uo]; unfold mag; omega)
    have := Int.le_of_dvd (show 0 < t-O by omega) (Int.dvd_sub tg og); omega
  have dist : t=X ∨ t+2*U ≤ X ∨ X+2*U ≤ t ∨ (t=O-U ∧ X=O) := by
    by_cases k : t < O
    · have g := Int.dvd_sub gx (dc (by decide : (2:Int) ∣ 8) s.do')
      by_cases j : X=O
      · omega
      have := Int.le_of_dvd (show 0 < X-O by omega) g; omega
    have tg := wt.grid s.n s.pu.twice (by rw [scale_mul 2 s.uo]; unfold mag; omega)
    by_cases h : t=X
    · omega
    by_cases h' : t<X
    · have := Int.le_of_dvd (show 0 < X-t by omega) (Int.dvd_sub gx tg); omega
    have := Int.le_of_dvd (show 0 < t-X by omega) (Int.dvd_sub tg gx); omega
  have bot : O-U < C+v := by omega
  constructor
  · unfold mag; omega
  rw [←rh]; apply le_near s.n w; omega
#print axioms sparse
end Division.Away
