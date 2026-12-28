import ClassicalFPP.ResolvingExteriorSigns

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open ClassicalFPP.Representations
open scoped BigOperators

namespace ClassicalFPP.ResolvingDiagonal

universe u

theorem linearMap_sign {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (f : V₁ →ₗ[ℂ] V₂) (s : ℤˣ) (x : V₁) :
    f (s • x) = s • f x :=
  map_zsmul f (s : ℤ) x

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local notation "s" => ComplexShape.up ℕ

private theorem resolvingVerticalSign (p : ℕ) :
    (s).ε p = (p : ℤ).negOnePow := by
  change (-1 : ℤˣ) ^ p = (p : ℤ).negOnePow
  simp [Int.negOnePow_def, zpow_natCast]

private theorem pairLinearMap_units_smul
    {V W₀ : Representations.{u} P} (u : ℤˣ) (f : V ⟶ W₀) :
    linearMap (u • f) = u • linearMap f := by
  let F : (V ⟶ W₀) →+ (V.V →ₗ[ℂ] W₀.V) :=
    { toFun := linearMap, map_add' := linearMap_add, map_zero' := linearMap_zero V W₀ }
  exact map_zsmul F (u : ℤ) f

attribute [local instance] Representations.hasTotal_natCochain

variable {C : Type*} [Category C] [Abelian C] [Linear ℂ C] {X Y : C}
  (J : ProjectiveResolution X) (I : InjectiveResolution Y)
  (K : HomologicalComplex₂ (Representations.{u} P) (s) (s)) (r : ℕ)
  (E : (p a : ℕ) → (J.complex.X a ⟶ I.cocomplex.X p) →ₗ[ℂ] ((K.X p).X (a + r)).V)

local notation:max "Ndiag" n:arg => NatCochainDiagonal n
local notation:max "HC" n:arg => CochainComplex.HomComplex.Cochain J.cochainComplex I.cochainComplex n
local notation "c" => resolvingHomComponent J I
local notation "sgn" => resolvingExteriorSign

/-- Sum of the images of the components of a Hom cochain after a fixed
shift of the vertical degree, with the exterior differential sign. -/
def value (n : ℕ) (z : HC n) : ((K.total s).X (n + r)).V :=
  shiftedDiagonalSum K n r (fun q ↦
    sgn q.val.2 • E q.val.1 q.val.2 (c z q.val.1 q.val.2 (by exact_mod_cast q.property)))

theorem value_sub (n : ℕ) (z w : HC n) :
    value J I K r E n (z - w) = value J I K r E n z - value J I K r E n w := by
  classical
  simp only [value, shiftedDiagonalSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [resolvingHomComponent, CochainComplex.HomComplex.Cochain.sub_v, Preadditive.sub_comp,
    Preadditive.comp_sub, map_sub, smul_sub]

/-- Compatibility of component evaluation with the two differentials
implies compatibility of the signed diagonal sum with the total differential. -/
theorem value_d
    (hHorz : ∀ (p a : ℕ) (f : J.complex.X a ⟶ I.cocomplex.X p),
      linearMap ((K.d p (p + 1)).f (a + r)) (E p a f) =
        E (p + 1) a (f ≫ I.cocomplex.d p (p + 1)))
    (hVert : ∀ (p a : ℕ) (f : J.complex.X a ⟶ I.cocomplex.X p),
      linearMap (eqToHom (congrArg (K.X p).X (Nat.add_right_comm a 1 r).symm))
        (linearMap ((K.X p).d (a + r) (a + r + 1)) (E p a f)) =
        E p (a + 1) (J.complex.d (a + 1) a ≫ f))
    (n : ℕ) (z : HC n) :
    linearMap ((K.total s).d (n + r) (n + r + 1)) (value J I K r E n z) =
      linearMap (eqToHom (congrArg (K.total s).X (Nat.add_right_comm n 1 r)))
        (value J I K r E (n + 1) (δ n ((n + 1 : ℕ) : ℤ) z)) := by
  classical
  letI := Fintype.ofFinite (Ndiag n)
  letI := Fintype.ofFinite (Ndiag (n + 1))
  let incl (q : Ndiag (n + 1)) :=
    K.ιTotal s q.val.1 (q.val.2 + r) (n + r + 1) (by
      change q.val.1 + (q.val.2 + r) = n + r + 1
      have h := q.property
      omega)
  let H (q : Ndiag (n + 1)) :=
    linearMap (incl q) (sgn q.val.2 • E q.val.1 q.val.2
      (resolvingHomHorizontal J I z q.val.1 q.val.2 q.property))
  let V (q : Ndiag (n + 1)) :=
    linearMap (incl q) (sgn q.val.2 • E q.val.1 q.val.2
      (((n + 1 : ℕ) : ℤ).negOnePow •
        resolvingHomVertical J I z q.val.1 q.val.2 q.property))
  have hH : H ((natCochainDiagonalHorizontalSucc n) none) = 0 := by
    dsimp only [H, natCochainDiagonalHorizontalSucc, resolvingHomHorizontal]
    erw [map_zero (E 0 (n + 1)),smul_zero,map_zero]
  have hV : V ((natCochainDiagonalVerticalSucc n) none) = 0 := by
    dsimp only [V, natCochainDiagonalVerticalSucc, resolvingHomVertical]
    erw [smul_zero,map_zero (E (n + 1) 0),smul_zero,map_zero]
  unfold value
  rw [shiftedDiagonalSum_d K n r]
  conv_rhs => rw [shiftedDiagonalSum, map_sum]
  calc
    _ = ∑ q : Ndiag n, (H ((natCochainDiagonalHorizontalSucc n) (some q)) +
        V ((natCochainDiagonalVerticalSucc n) (some q))) := by
      apply Finset.sum_congr rfl
      intro q _
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [H, incl, natCochainDiagonalHorizontalSucc, resolvingHomHorizontal]
        erw [linearMap_sign (linearMap ((K.d q.val.1 (q.val.1 + 1)).f (q.val.2 + r))), hHorz] <;> rfl
      · let p := q.val.1
        let a := q.val.2
        let e := (Nat.add_right_comm a 1 r).symm
        have hn : (n : ℤ) + 1 = (p : ℤ) + (a + 1 : ℕ) := by
          have h := q.property
          dsimp [p, a]
          omega
        dsimp only [V, incl, natCochainDiagonalVerticalSucc, resolvingHomVertical]
        rw [show ComplexShape.ε₂ (s) (s) (s) (q.val.1, q.val.2 + r) = (s).ε q.val.1 from rfl]
        erw [Nat.cast_add,Nat.cast_one,hn, linearMap_sign (E p (a + 1)), smul_smul, resolvingExteriorSign_vertical,
          resolvingVerticalSign]
        erw [← hVert p a]
        simp only [pairLinearMap_units_smul, LinearMap.smul_apply, linearMap_sign,
          mul_smul]
        erw [total_inclusion_vertical_cast K _ p _ _ e] <;> rfl
    _ = ∑ q : Ndiag (n + 1), (H q + V q) :=
      (sum_natCochainDiagonal_components n H V hH hV).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      have hcomp (m : ℤ) (hm : m = (n : ℤ) + 1) :
          c (δ n m z) q.val.1 q.val.2 (by have h := q.property; omega) =
          resolvingHomHorizontal J I z q.val.1 q.val.2 q.property +
            ((n + 1 : ℕ) : ℤ).negOnePow •
              resolvingHomVertical J I z q.val.1 q.val.2 q.property := by
        subst m
        exact resolvingHomComponent_d J I z q.val.1 q.val.2 q.property
      rw [hcomp (↑(n + 1 : ℕ)) (by omega)]
      have hi := total_inclusion_degree_cast K (n + 1 + r) (n + r + 1)
        q.val.1 (q.val.2 + r) (Nat.add_right_comm n 1 r) (by have h := q.property; omega)
      rw [← LinearMap.comp_apply, ← linearMap_comp, hi, map_add, smul_add, map_add]

/-- An augmented projective representative is supported in resolving degree zero. -/
theorem value_projective (n : ℕ) (f : J.complex.X n ⟶ Y)
    (hf : J.complex.d (n + 1) n ≫ f = 0) :
    value J I K r E n ((projectiveResolutionExtCocycle J n f hf).postcomp I.ι').1 =
      linearMap (K.ιTotal s 0 (n + r) (n + r) (Nat.zero_add _))
        (sgn n • E 0 n (f ≫ I.ι.f 0)) := by
  classical
  letI := Fintype.ofFinite (Ndiag n)
  let q₀ : Ndiag n := ⟨(0, n), Nat.zero_add _⟩
  unfold value shiftedDiagonalSum
  rw [Finset.sum_eq_single q₀]
  · dsimp only [q₀]
    rw [resolvingHomComponent_projective_augmented]
  · intro q _ hq
    have hp : q.val.1 ≠ 0 := by
      intro he
      apply hq
      apply Subtype.ext
      exact Prod.ext he (show q.val.2 = n by have h := q.property; omega)
    dsimp only
    rw [resolvingHomComponent_projective_augmented_zero J I n f hf q.val.1 q.val.2 (by have h := q.property; omega) hp,
      map_zero, smul_zero, map_zero]
  · exact fun h ↦ (h (Finset.mem_univ q₀)).elim

/-- An augmented injective representative is supported in projective degree zero. -/
theorem value_injective (n : ℕ) (g : X ⟶ I.cocomplex.X n)
    (hg : g ≫ I.cocomplex.d n (n + 1) = 0) :
    value J I K r E n ((injectiveResolutionExtCocycle I n g hg).precomp J.π').1 =
      linearMap (K.ιTotal s n (0 + r) (n + r) (congrArg (n + ·) (Nat.zero_add r)))
        (E n 0 (J.π.f 0 ≫ g)) := by
  classical
  letI := Fintype.ofFinite (Ndiag n)
  let q₀ : Ndiag n := ⟨(n, 0), Nat.add_zero _⟩
  unfold value shiftedDiagonalSum
  rw [Finset.sum_eq_single q₀]
  · dsimp only [q₀]
    rw [resolvingHomComponent_injective_augmented, resolvingExteriorSign, one_smul]
  · intro q _ hq
    have ha : q.val.2 ≠ 0 := by
      intro he
      apply hq
      apply Subtype.ext
      exact Prod.ext (show q.val.1 = n by have h := q.property; omega) he
    dsimp only
    rw [resolvingHomComponent_injective_augmented_zero J I n g hg q.val.1 q.val.2 (by have h := q.property; omega) ha,
      map_zero, smul_zero, map_zero]
  · exact fun h ↦ (h (Finset.mem_univ q₀)).elim

/-- The image of a cycle of nonzero class under a quasi-isomorphism
of complexes of joint modules again has nonzero class. -/
theorem nonzeroClass_map {D₁ D₂ : CochainComplex (Representations.{u} P) ℕ}
    (f : D₁ ⟶ D₂) [QuasiIso f] (m : ℕ) (y : (D₁.cycles m).V)
    (hy : linearMap (D₁.homologyπ m) y ≠ 0) :
    linearMap (D₂.homologyπ m) (linearMap (HomologicalComplex.cyclesMap f m) y) ≠ 0 := by
  let u := HomologicalComplex.homologyMap f m
  have he : linearMap u (linearMap (D₁.homologyπ m) y) =
      linearMap (D₂.homologyπ m) (linearMap (HomologicalComplex.cyclesMap f m) y) :=
    LinearMap.congr_fun (congrArg linearMap (HomologicalComplex.homologyπ_naturality f m)) y
  intro hz
  exact hy ((injective_of_mono u) (he.trans (hz.trans (map_zero (linearMap u)).symm)))

end ClassicalFPP.ResolvingDiagonal
