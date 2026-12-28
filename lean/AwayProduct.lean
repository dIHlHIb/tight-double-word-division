import AwaySparse
namespace Division.Away
open Binary
set_option maxHeartbeats 1000000
variable {N T G U O x C B v h l : Int}

-- Moving the sum by rounding its last term cannot leave a word interval.
theorem keep (s : Scale N T G U O) {m e : Int} (gm : U ∣ m) (ge : U ∣ e)
    (bm : mag m ≤ 4*U) (be : e ≤ 4*U) (b : mag (m+v) ≤ e) :
    mag (m+near N v) ≤ e := by
  have z := s.sizes
  have w : Word N (e-m) :=
    ⟨_,s.pu,Int.dvd_sub ge gm,by rw [s.uo]; have := bounds m; have := bounds (m+v); unfold mag; omega⟩
  have w' : Word N (-e-m) :=
    ⟨_,s.pu,Int.dvd_sub (Int.dvd_neg.mpr ge) gm,by rw [s.uo]; have := bounds m; have := bounds (m+v); unfold mag; omega⟩
  have := rng b
  have := near_le s.n w (show v ≤ e-m by omega)
  have := le_near s.n w' (show -e-m ≤ v by omega)
  unfold mag; omega

/-- A large tick bound for the residual of rounding the sum c+v, including
the asymmetric gap above 2. -/
theorem residual_bound (s : Scale N T G U O) {A : Int}
    (ap : 0 ≤ A) (au : A < 2*O+U) :
    0 ≤ near N A ∧ near N A ≤ 2*O ∧ mag (A-near N A) ≤ U := by
  have z := s.sizes
  have a := le_near s.n (Word.zero s.n) ap
  by_cases k : A ≤ 2*O
  · have j := bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=A)
      (by rw [posmag ap]; omega)
    rw [posmag a] at j
    omega
  have m := dc (by decide : (4:Int) ∣ 8) s.do'
  have i := bin s.n (p4 s.pu) (scale_mul 4 s.uo) (x:=A)
    (by unfold mag; omega) (by unfold mag; omega) (dm m 2) (by omega)
  rw [i]; unfold mag; omega

/-- Here C = yt, B = bt. All quantities are expressed in product ticks. -/
structure ProductData (N G U O x C B v h l : Int) : Prop where
  normalized : near N (h+l) = h
  lowWord : Word N l
  high : O < 2*h ∧ h ≤ 2*O
  low : mag l ≤ U
  grid : U ∣ h
  extra : G < mag (h+l-C-B) → mag (x-(h+l)) ≤ 2*U ∧ O ≤ h
  close : mag (C+v-x) ≤ 2*U → mag (h+l-x) ≤ 2*U
  exactC : C=x → mag v ≤ U → mag (h+l-x) ≤ U
  sum : mag (h+l-C-v) ≤ G
  rough : mag (h+l-x) ≤ 3*U-G
  fine : 2*mag (h+l-C-B) ≤ 3*G

theorem product (s : Scale N T G U O) (n : 16 ≤ N)
    (xl : O ≤ x) (xu : x ≤ 2*O-2*U) (cu : C ≤ 2*O)
    (gx : 2*U ∣ x) (cl : O-U ≤ C) (cx : mag (x-C) < 2*U) (cg : 2*G ∣ C) (vb : mag B ≤ 2*U)
    (rv : near N B = v) (v2 : mag v < 2*U) (cr : mag (C+v-x) ≤ 3*U-2*G)
    {c e t f : Int} (rc : near N C = c) (re : C-c = e)
    (sf : pair N c v = (t,f))
    (hl : pair N t (near N (f+e)) = (h,l)) :
    ProductData N G U O x C B v h l := by
  have z := s.large n
  have xc := bounds (x-C)
  have cv := rng cr; have vs := bounds v
  have b := bound s.n s.pg.twice (scale_mul 2 s.gu) vb
  rw [rv] at b
  have bv := rng b.2
  have r1 := bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=C) (by unfold mag; omega)
  rw [rc,re] at r1
  have ec := bounds e; have cc := bounds c
  have wc := rounded s.n C; rw [rc] at wc
  have wv := rounded s.n B; rw [rv] at wv
  have sum := pair_sum s.n wc wv (by omega)
  rw [sf] at sum
  dsimp only at sum
  have rt : near N (c+v) = t := congrArg Prod.fst sf
  have wt := rounded s.n (c+v); rw [rt] at wt
  have d4 := dc (by decide : (4:Int) ∣ 8) s.do'
  have tl : O-5*U ≤ t := by
    have d := base s.do'
    have a : Word N (O-5*U) := ⟨U,s.pu,Int.dvd_sub d (times U 5),
        by rw [s.uo]; unfold mag; omega⟩
    rw [←rt]; exact le_near s.n a (by omega)
  have fe : mag (f+e) ≤ 2*U := by
    by_cases j : c+v ≤ 2*O
    · have a := (bound s.n s.pu.twice (scale_mul 2 s.uo)
        (x:=c+v) (by unfold mag; omega)).1
      rw [rt] at a; have := bounds (c+v-t); unfold mag; omega
    have a := bin s.n (p4 s.pu) (scale_mul 4 s.uo) (x:=c+v) (by unfold mag; omega)
      (by unfold mag; omega) (dm d4 2) (by omega)
    rw [rt] at a; unfold mag; omega
  have k := bound s.n s.pg.twice (scale_mul 2 s.gu) fe
  have out := pair_sum s.n wt (rounded s.n (f+e)) (by have := bounds t; omega)
  rw [hl] at out; dsimp only at out
  have norm : near N (h+l) = h := by rw [out]; exact congrArg Prod.fst hl
  have wlo : Word N l := by rw [←show (pair N t (near N (f+e))).2=l from congrArg Prod.snd hl]; exact rounded s.n _
  have sumerr : mag (h+l-C-v) ≤ G := by
    have := bounds (f+e-near N (f+e)); unfold mag; omega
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
  have lim {i : Int} (gi : U ∣ i) (bi : i ≤ 2*U) (bi' : mag (C+v-x) ≤ i) :
      mag (h+l-x) ≤ i := by
    have := rng fe; have := rng bi'
    rw [out,show t+near N (f+e)-x=t-x+near N (f+e) by omega]
    apply keep s (Int.dvd_sub tg (base gx)) gi (by unfold mag; omega) (by omega)
    rw [show t-x+(f+e)=C+v-x by omega]; exact bi'
  have core : 2*mag (h+l-C-B) ≤ 3*G ∧
      (G < mag (h+l-C-B) → mag (x-(h+l)) ≤ 2*U ∧ O ≤ h) := by
    by_cases small : mag v < U
    · have lowerr := low s.n s.pg s.gu (x:=v) (t:=B-v)
        (by rw [show v+(B-v)=B by omega,rv]) small
      have := bounds (B-v)
      constructor
      · unfold mag; omega
      intro large
      have far : U < mag (f+e) := by
        by_cases j : mag (f+e) ≤ U
        · have k' := (bound s.n s.pg s.gu j).1
          have := bounds (f+e-near N (f+e))
          have := bounds (h+l-C-B); omega
        omega
      rw [rel] at far fe out
      exact sparse s n xl gx cl cx (by rw [re]; omega) wc wt rc rt out norm fe small far
    have w := wv.grid s.n s.pg.twice (by rw [scale_mul 2 s.gu]; omega)
    have i : 2*G ∣ f+e := by rw [rel]; exact Int.dvd_sub (Int.dvd_add cg w) (Int.dvd_trans g2 tg)
    have u : Word N (f+e) := ⟨_,s.pg.twice,i,by rw [scale_mul 2 s.gu]; omega⟩
    rw [fix s.n u] at out
    have := bounds (B-v)
    have g : mag (h+l-C-B) ≤ G := by unfold mag; omega
    exact ⟨by omega,by intro; omega⟩
  refine ⟨norm,wlo,⟨high,rb.2.1⟩,rb.2.2,grid,core.2,lim (times U 2) (by omega),
    ?_,sumerr,by unfold mag; omega,core.1⟩
  intro eq uu
  exact lim (Int.dvd_refl _) (by omega) (by rw [eq,show x+v-x=v by omega]; exact uu)
#print axioms product
end Division.Away
