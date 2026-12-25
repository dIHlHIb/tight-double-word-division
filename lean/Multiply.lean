import Division
namespace Division
open Binary
set_option linter.unusedVariables false
variable {N T G U O x C B v h l : Int}
theorem rng {x d : Int} (j : mag x ≤ d) : -d ≤ x ∧ x ≤ d := by unfold mag at *; omega
theorem posmag {x : Int} (j : 0 ≤ x) : mag x = x := by unfold mag; omega

/-- A large tick bound for the residual of rounding the sum c+v, including
the asymmetric gap above 2. -/
theorem residual_bound (s : Scale N T G U O) {A : Int}
    (ap : 0 ≤ A) (au : A < 2*O+U) :
    0 ≤ rn N A ∧ rn N A ≤ 2*O ∧ mag (A-rn N A) ≤ U := by
  have z := s.sizes
  have a := le_rn s.n (Word.zero s.n) ap
  by_cases k : A ≤ 2*O
  · have j := bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=A)
      (by rw [posmag ap]; omega)
    rw [posmag a] at j
    omega
  have m := dc (by decide : (4:Int) ∣ 8) s.do'
  have i := bin s.n (p4 s.pu) (scale_mul 4 s.uo) (x:=A)
    (by omega) (by omega) (dm m 2) (.inl (by omega))
  rw [i]; unfold mag; omega

/-- Here C = yt, B = bt. All quantities are expressed in product ticks. -/
structure ProductData (N G U O x C B v h l : Int) : Prop where
  normalized : rn N (h+l) = h
  lowWord : Word N l
  high : O < 2*h ∧ h ≤ 2*O
  low : mag l ≤ U
  grid : U ∣ h
  coarse : U < 2*mag B → G ∣ l
  sum : mag (h+l-C-v) ≤ G
  rough : mag (h+l-x) ≤ 3*U-G
  fine : 2*mag (h+l-C-B) ≤ 3*G

theorem product (s : Scale N T G U O) (n : 16 ≤ N)
    (xl : O ≤ x) (xu : x ≤ 2*O-2*U) (cu : C ≤ 2*O)
    (cx : mag (x-C) ≤ 2*U) (cg : 2*G ∣ C) (vb : mag B ≤ 2*U)
    (rv : rn N B = v) (cr : mag (C+v-x) ≤ 3*U-2*G)
    {c e t f : Int} (rc : rn N C = c) (re : C-c = e)
    (sf : fast N c v = (t,f))
    (hl : fast N t (rn N (f+e)) = (h,l)) :
    ProductData N G U O x C B v h l := by
  have z := s.large n
  have xc := rng cx
  have cv := rng cr
  have b := bound s.n s.pg.twice (scale_mul 2 s.gu) vb
  rw [rv] at b
  have bv := rng b.2
  have r1 := bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=C) (by unfold mag; omega)
  rw [rc,re] at r1
  have ec := bounds e; have cc := bounds c
  have wc := rounded s.n C; rw [rc] at wc
  have wv := rounded s.n B; rw [rv] at wv
  have sum := fast_sum s.n wc wv (by omega)
  rw [sf] at sum
  dsimp only at sum
  have rt : rn N (c+v) = t := congrArg Prod.fst sf
  have wt := rounded s.n (c+v); rw [rt] at wt
  have d4 := dc (by decide : (4:Int) ∣ 8) s.do'
  have tl : O-5*U ≤ t := by
    have d := base s.do'
    have a : Word N (O-5*U) := ⟨U,s.pu,Int.dvd_sub d (times U 5),
        by rw [s.uo]; unfold mag; omega⟩
    rw [←rt]; exact le_rn s.n a (by omega)
  have fe : mag (f+e) ≤ 2*U := by
    by_cases j : c+v ≤ 2*O
    · have a := (bound s.n s.pu.twice (scale_mul 2 s.uo)
        (x:=c+v) (by unfold mag; omega)).1
      rw [rt] at a; have := bounds (c+v-t); unfold mag; omega
    have a := bin s.n (p4 s.pu) (scale_mul 4 s.uo) (x:=c+v) (by omega)
      (by omega) (dm d4 2) (.inr ⟨by omega,by omega,by
        rw [show 2*(4*U)=8*U by omega]; exact dm s.do' 2⟩)
    rw [rt] at a; unfold mag; omega
  have k := bound s.n s.pg.twice (scale_mul 2 s.gu) fe
  have out := fast_sum s.n wt (rounded s.n (f+e)) (by have := bounds t; omega)
  rw [hl] at out; dsimp only at out
  have norm : rn N (h+l) = h := by rw [out]; exact congrArg Prod.fst hl
  have wlo : Word N l := by rw [←show (fast N t (rn N (f+e))).2=l from congrArg Prod.snd hl]; exact rounded s.n _
  have sumerr : mag (h+l-C-v) ≤ G := by
    have := bounds (f+e-rn N (f+e)); unfold mag; omega
  have coarse := rng sumerr
  have rb := residual_bound s (A:=h+l) (by omega) (by omega)
  rw [norm,show h+l-h=l by omega] at rb
  have bl := rng rb.2.2
  have high : O < 2*h := by omega
  have gh := (rounded s.n (h+l))
  rw [norm] at gh
  have grid := gh.grid s.n s.pu (by rw [s.uo,posmag (by omega : 0 ≤ h)]; omega)
  have tg := wt.grid s.n s.pu (by rw [s.uo,posmag (by omega : 0 ≤ t)]; omega)
  have g2 := dc (by decide : (2:Int) ∣ 8) s.du
  have rel : f+e = C+v-t := by omega
  refine ⟨norm,wlo,⟨high,rb.2.1⟩,rb.2.2,grid,?_,sumerr,by unfold mag; omega,?_⟩
  · intro sB
    have w : G ∣ v := by
      by_cases r : 2*mag v < U
      · have d := s.pt
        obtain ⟨m,eq⟩ := s.pg
        cases m with
        | zero => change G=1 at eq; omega
        | succ m =>
          let g := radix m
          have eg : G = 2*g := by rw [eq,Nat.pow_succ,Int.natCast_mul]; unfold g radix; omega
          have half : Word N (N*g) := ⟨_,pow_radix m,times ..,by
            change mag (N*g) ≤ N*g; rw [posmag (Int.le_of_lt (Int.mul_pos s.n.pos (pow_radix m).pos))]; exact Int.le_refl _⟩
          have gu := s.gu
          rw [eg,Int.mul_left_comm] at gu
          have := le_rn s.n half (by omega : N*g ≤ mag B)
          rw [←mag_rn s.n,rv] at this; omega
      exact wv.grid s.n s.pg (by rw [s.gu]; omega)
    have a := Int.dvd_trans (base s.du) tg
    have b' := Int.dvd_trans (base s.du) grid
    have i : G ∣ f+e := by rw [rel]; exact Int.dvd_sub (Int.dvd_add (base cg) w) a
    rw [show l=t+rn N (f+e)-h by omega]
    exact Int.dvd_sub (Int.dvd_add a (round_grid s.n s.pg i)) b'
  · by_cases j : mag B ≤ U
    · have r := (bound s.n s.pg s.gu j).1
      rw [rv] at r; have := bounds (B-v); unfold mag; omega
    have w : 2*G ∣ v := by
      have uw : Word N U := ⟨G,s.pg,base s.du,by rw [s.gu]; unfold mag; omega⟩
      have i := le_rn s.n uw (by omega : U ≤ mag B)
      rw [←mag_rn s.n,rv] at i
      exact wv.grid s.n s.pg.twice (by rw [scale_mul 2 s.gu]; omega)
    have i : 2*G ∣ f+e := by rw [rel]; exact Int.dvd_sub (Int.dvd_add cg w) (Int.dvd_trans g2 tg)
    have u : Word N (f+e) := ⟨_,s.pg.twice,i,by rw [scale_mul 2 s.gu]; omega⟩
    rw [u.fix s.n] at out
    have := bounds (B-v); unfold mag; omega

#print axioms product
end Division
