import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinarySourceHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHighestSpace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactIrreducible

/-! Multiplicity at most one for the original quaternionic source and actual inducing coefficient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private theorem hom_zero_of_finrank_one
    {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (e : TauCeti.Comodule ℂ B W)
    (hdim : Module.finrank ℂ V = 1) (u : V) (hu : u ≠ 0) :
    letI := c
    letI := e
    ∀ f : Hom ℂ B V W, f u = 0 → f = 0 := by
  letI := c
  letI := e
  intro f hf
  apply Hom.ext
  intro x
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hdim x
  change f.toLinearMap u = 0 at hf
  change f.toLinearMap x = 0
  rw [← ha, map_smul, hf, smul_zero]

private theorem restricted_hom_atPoint
    {A B V W : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (r : A →ₐc[ℂ] B) (c : TauCeti.Comodule ℂ A V) (e : TauCeti.Comodule ℂ B W) :
    letI := corestrictRationalComodule r.toCoalgHom c
    letI := e
    ∀ (f : Hom ℂ B V W) (p : B →ₐ[ℂ] ℂ) v,
      f (atPoint (p.comp r.toAlgHom) c v) = atPoint p e (f v) := by
  letI := corestrictRationalComodule r.toCoalgHom c
  letI := e
  intro f p v
  have hc : atPoint p (corestrictRationalComodule r.toCoalgHom c) v =
      atPoint (p.comp r.toAlgHom) c v := by
    change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  exact (congrArg f hc).symm.trans (atPoint_natural p f.toLinearMap f.map_coact v).symm

private theorem hom_dimension_of_detection
    {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (e : TauCeti.Comodule ℂ B W)
    (L : Submodule ℂ V) (K : Submodule ℂ W)
    (hdim : Module.finrank ℂ L = 1) (ht : Module.finrank ℂ K = 1) :
    letI := c
    letI := e
    (∀ u ∈ L, u ≠ 0 → ∀ f : Hom ℂ B V W, f ≠ 0 → f u ≠ 0) →
    (∀ u ∈ L, ∀ f : Hom ℂ B V W, f u ∈ K) → Module.finrank ℂ (Hom ℂ B V W) ≤ 1 := by
  letI := c
  letI := e
  letI : AddCommGroup (Hom ℂ B V W) := Module.addCommMonoidToAddCommGroup ℂ
  intro hdet hmem
  have hL : L ≠ ⊥ := by intro hz; rw [hz] at hdim; simp at hdim
  obtain ⟨u,hu,hu0⟩ := L.ne_bot_iff.mp hL
  let J : Hom ℂ B V W →ₗ[ℂ] K :=
    { toFun := fun f ↦ ⟨f u,hmem u hu f⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hJ : Function.Injective J := by
    apply (LinearMap.ker_eq_bot (f := J)).mp
    apply le_antisymm _ bot_le
    intro f hf
    change f = 0
    by_contra hf0
    exact hdet u hu hu0 f hf0 (congrArg Subtype.val (LinearMap.mem_ker.mp hf))
  letI : Module.Finite ℂ K := Module.finite_of_finrank_eq_succ ht
  letI : Module.Finite ℂ (Hom ℂ B V W) := Module.Finite.of_injective J hJ
  exact (LinearMap.finrank_le_finrank_of_injective hJ).trans_eq ht


section Factor
variable (a b : ℕ)
local notation "ε" => signaturePlaneSign (Fin a) (Fin b)
local notation "P" => originalQuaternionicSymplecticCartanPair a b
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

private theorem negative_factor (ha : 0 < a) (hb : 0 < b)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a b)) (lam : Weight b)
    (hδ : (originalQuaternionicCompactWeightData a b).IsHighestWeight δ
      (originalQuaternionicRowWeight a b (fun _ ↦ 0) lam)) :
    ∃ η : CompactType (quaternionicCompactCoordinateAlgebra b),
      ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
        ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a b) →ₐ[ℂ] ℂ) x,
          E (atPoint k δ.action x) =
            atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra a)
              (quaternionicCompactCoordinateAlgebra b)).toAlgHom) η.action (E x) := by
  cases a with
  | zero => omega
  | succ p =>
    cases b with
    | zero => omega
    | succ q =>
      obtain ⟨η, _, E, hE⟩ := originalQuaternionic_zero_left_factor p q δ lam hδ
      exact ⟨η, E, hE⟩
end Factor

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "L" => quaternionicResidualOrdinarySourceWeightSpace s m
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem zero_source_dimension (hs : s = 0)
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    Module.finrank ℂ (Fin δ.dim → ℂ) = 1 := by
  subst s
  have hw : originalQuaternionicRowWeight (0 + m) 0 (fun _ ↦ 0) lam = 0 := by
    simp [originalQuaternionicRowWeight, minusculeRowWeight]
  rw [hw] at hδ
  obtain ⟨e, _⟩ := (originalQuaternionicSymplecticCartanPair (0 + m) 0).compactType_zero_highest_trivial
    (quaternionicCompactProductAlgebraicPointsSeparate (0 + m) 0)
    (quaternionicCompactProductCoordinate_connected (0 + m) 0)
    (originalQuaternionicCompactWeightData (0 + m) 0) δ hδ
  simpa using e.finrank_eq

/-- Every nonzero rational intertwiner into the actual inducing coefficient
is nonzero on every nonzero vector in the original highest-character line. -/
theorem quaternionicResidualOrdinaryHom_detects_highest
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam))
    (u : Fin δ.dim → ℂ) (hu : u ∈ L δ (fun i ↦ (lam i : ℤ))) (hu0 : u ≠ 0) :
    letI := c δ
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 → f u ≠ 0 := by
  letI := c δ
  letI := (Z lam).coaction
  intro f hf hfu
  by_cases hs : s = 0
  · exact hf (hom_zero_of_finrank_one (c δ) (Z lam).coaction
      (zero_source_dimension s m hs δ lam hδ) u hu0 f hfu)
  · obtain ⟨η, E, hE⟩ := negative_factor (s + m) s (by omega) (Nat.pos_of_ne_zero hs) δ lam hδ
    let T := DiagonalLaurentCoordinate (Fin s)
    let t := corestrictRationalComodule (quaternionicCompactDiagonalCoordinate s).toCoalgHom η.action
    let F := f.toLinearMap.comp E.symm.toLinearMap
    let p := fun z : Fin s → ℂˣ ↦ quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)
    let e := fun z ↦ atPoint (p z) (Z lam).coaction
    let χ := fun z : Fin s → ℂˣ ↦ ∏ i, (z i : ℂ) ^ lam i
    have he (z : Fin s → ℂˣ) (x : Fin δ.dim → ℂ) :
        E (atPoint ((p z).comp (r).toAlgHom) δ.action x) =
          atPoint (quaternionicCompactDiagonalPoint s z) η.action (E x) := by
      rw [hE, quaternionicResidualOrdinaryDiagonalPoint_right]
    have hfpoint (q : B →ₐ[ℂ] ℂ) (x : Fin δ.dim → ℂ) :
        f (atPoint (q.comp (r).toAlgHom) δ.action x) = atPoint q (Z lam).coaction (f x) :=
      restricted_hom_atPoint (r) δ.action (Z lam).coaction f q x
    have htAt (z : Fin s → ℂˣ) (x : Fin η.dim → ℂ) :
        atPoint (SectionFour.diagonalLaurentEvaluation s z) t x =
          atPoint (quaternionicCompactDiagonalPoint s z) η.action x :=
      SectionFour.pairCoordinate_corestrict_atPoint (quaternionicCompactDiagonalCoordinate s)
        η.action (SectionFour.diagonalLaurentEvaluation s z) x
    have hF (z : Fin s → ℂˣ) (x : Fin η.dim → ℂ) :
        F (atPoint (SectionFour.diagonalLaurentEvaluation s z) t x) = e z (F x) := by
      have hx := he z (E.symm x)
      rw [LinearEquiv.apply_symm_apply] at hx
      have hx' : E.symm (atPoint (quaternionicCompactDiagonalPoint s z) η.action x) =
          atPoint ((p z).comp (r).toAlgHom) δ.action (E.symm x) := by
        apply E.injective
        rw [LinearEquiv.apply_symm_apply]
        exact hx.symm
      change f (E.symm (atPoint (SectionFour.diagonalLaurentEvaluation s z) t x)) = _
      exact (congrArg (fun a ↦ f (E.symm a)) (htAt z x)).trans
        ((congrArg f hx').trans (hfpoint (p z) (E.symm x)))
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    let y := C.symm (quaternionicResidualCoefficientHighest lam)
    have hy : y ≠ 0 := by
      intro hz
      apply quaternionicResidualCoefficientHighest_ne_zero lam
      exact (C.apply_symm_apply _).symm.trans ((congrArg C hz).trans (map_zero C))
    have hyχ : ∀ z, e z y = χ z • y := fun z ↦
      quaternionicResidualOrdinaryHighest_diagonal s m lam z (fun _ ↦ 1)
    obtain ⟨x, hx⟩ := quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam (c δ) f hf y
    have hFy : y ∈ F.range := ⟨E x, by simpa only [F, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Hom.coe_toLinearMap] using hx⟩
    obtain ⟨v, hvF, hvχ⟩ := diagonalLaurent_lift_character s t e F hF χ y hyχ hFy
    have hvL : E.symm v ∈ L δ (fun i ↦ (lam i : ℤ)) := by
      apply (quaternionicResidualOrdinarySourceWeightSpace_mem_iff s m δ η E hE _ _).mpr
      rw [LinearEquiv.apply_symm_apply]
      apply (Submodule.mem_iInf _).mpr
      intro z
      apply Module.End.mem_eigenspace_iff.mpr
      have hvz := hvχ z
      rw [htAt z v] at hvz
      simpa only [χ, Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val] using hvz
    let uL : L δ (fun i ↦ (lam i : ℤ)) := ⟨u, hu⟩
    have huL : uL ≠ 0 := fun hz ↦ hu0 (congrArg Subtype.val hz)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' uL huL).mp
      (quaternionicResidualOrdinarySourceHighestSpace_finrank_all_ranks s m δ lam hδ) ⟨E.symm v, hvL⟩
    have ha' : E.symm v = a • u := (congrArg Subtype.val ha).symm
    have hfuL : f.toLinearMap u = 0 := hfu
    apply hy
    exact hvF.symm.trans ((congrArg f.toLinearMap ha').trans
      ((f.toLinearMap.map_smul a u).trans
        ((congrArg (fun w : (Z lam).V ↦ a • w) hfuL).trans (smul_zero a))))

/-- The original type of highest weight $(0^{s+m}\mid\lambda)$ has compact
branching multiplicity at most one in the actual inducing coefficient. -/
theorem quaternionicResidualOrdinaryHom_finrank_le_one
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := c δ
    letI := (Z lam).coaction
    Module.finrank ℂ (Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V) ≤ 1 := by
  letI := c δ
  letI := (Z lam).coaction
  refine hom_dimension_of_detection (c δ) (Z lam).coaction (L δ (fun i ↦ (lam i : ℤ)))
    (quaternionicResidualOrdinaryHighestSpace s m lam)
    (quaternionicResidualOrdinarySourceHighestSpace_finrank_all_ranks s m δ lam hδ)
    (quaternionicResidualOrdinaryHighestSpace_finrank s m lam)
    (quaternionicResidualOrdinaryHom_detects_highest s m δ lam hδ) ?_
  intro u hu f
  apply (Submodule.mem_iInf _).mpr
  intro z
  apply (Submodule.mem_iInf _).mpr
  intro w
  apply Module.End.mem_eigenspace_iff.mpr
  have huz := Module.End.mem_eigenspace_iff.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu z) w)
  have hn := restricted_hom_atPoint (r) δ.action (Z lam).coaction f
    (quaternionicResidualOrdinaryDiagonalPoint s m z w) u
  have hs : (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) = ∏ i, (z i : ℂ) ^ lam i := by
    simp only [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val]
  exact hn.symm.trans ((congrArg f huz).trans ((f.toLinearMap.map_smul _ u).trans
    (congrArg (fun a : ℂ ↦ a • f u) hs)))

end ClassicalFPP.SectionFive
