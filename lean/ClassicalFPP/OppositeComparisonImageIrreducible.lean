import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.PairTwistIrreducibility
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.GradedCoinductionMultiplicity
import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.InvariantEnvelopingMultiplicity

/-! The image of normalized ordinary opposite induction in normalized
coinduction, characterized by the inducing eigenspace. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "G" => (Q.grading : 𝔤)
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
set_option hygiene false in
local notation "C" => Q.normalizedCoinduced.{u, u, u} Z
local notation "ε" => Q.normalizedCoinductionCounit Z
local notation "gen" => compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
local notation "cmp" => Q.normalizedOppositeToCoinduced Z
local notation "H" => intertwinerImage (cmp)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical ordinary comparison has irreducible image. Every
nonzero submodule of that image meets the inducing eigenspace, and the
inducing eigenspace generates the image. -/
theorem normalizedOppositeComparisonImage_isIrreducible
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = G)
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (hZ : Z.IsIrreducible) :
    (H).IsIrreducible := by
  let p := intertwinerToImage (cmp)
  let m : (H) ⟶ (C) := ofMap (linearImage (cmp)).inclusion (linearImage (cmp)).inclusion_intertwines
  let J := (linearMap p).comp (gen)
  have hJ (v : Z.V) : (ε) (linearMap m (J v)) = v :=
    (LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (gen v)).trans
      (Q.comparisonCounit_generator (L) v)
  have hJinj : Function.Injective J := fun _ _ h ↦ by
    simpa only [hJ] using congrArg (fun v ↦ (ε) (linearMap m v)) h
  letI : Nontrivial Z.V := hZ.1
  have hL : (L).IsIrreducible := Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _
  letI := (L).coaction
  letI := (I).coaction
  letI := (C).coaction
  letI := (H).coaction
  obtain ⟨v₁, v₂, hv₁₂⟩ := exists_pair_ne Z.V
  refine ⟨nontrivial_of_ne (J v₁) (J v₂) (fun h ↦ hv₁₂ (hJinj h)), ?_⟩
  intro S hS
  by_cases hS₀ : S = ⊥
  · exact Or.inl hS₀
  right
  let S₀ : (H).StableSubmodule := ⟨S, hS⟩
  let N := S₀.asGK
  let i : N ⟶ (H) := ofMap S₀.inclusion S₀.inclusion_intertwines
  let n := i ≫ m
  have hn : Function.Injective (linearMap n) := Subtype.val_injective.comp Subtype.val_injective
  have hεne : (ε).comp (linearMap n) ≠ 0 := by
    intro hz
    have hn₀ : n = 0 := Q.normalizedCoinduction_hom_ext (Z := Z) (f := n) (g := 0)
      (by simpa only [linearMap_zero, LinearMap.comp_zero] using hz)
    obtain ⟨w, hw, hw₀⟩ := TauCeti.Subcomodule.ne_bot_iff.mp hS₀
    have hw' : linearMap n (⟨w, hw⟩ : N.V) = linearMap n 0 := by
      rw [hn₀, linearMap_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    exact hw₀ (congrArg Subtype.val (hn hw'))
  obtain ⟨E, w, F, hF, hw₀, hwpos, hFε, hFa⟩ :=
    Q.exists_normalizedCoinduced_grading_coordinates Z s hs
  letI := N.coaction
  let Aₙ : Module.End ℂ N.V := coactComponent (tangentFunctional B t)
  let Fₙ := F.comp (linearMap n)
  have hA : N.action G = Aₙ := ht ▸ N.differential t
  have hFn (v : N.V) (a : List E) : Fₙ (Aₙ v) a = w a • Fₙ v a := by
    change F (linearMap n (Aₙ v)) a = _
    rw [← hA]
    have hi : linearMap n (N.action G v) = (C).action G (linearMap n v) :=
      (morphism_intertwines n).1 G v
    exact (congrArg (fun y : (C).V ↦ F y a) hi).trans (hFa (linearMap n v) a)
  have hsum : (⨆ z : ℂ, Aₙ.eigenspace z) = ⊤ :=
    eigenspaces_eq_top_of_scalar_coordinates t Fₙ (hF.comp hn) w hFn
  have hdetect : ∃ z, ∃ v ∈ Aₙ.eigenspace z, (ε) (linearMap n v) ≠ 0 := by
    by_contra! h
    apply hεne
    have he : (⨆ z : ℂ, Aₙ.eigenspace z) ≤ ((ε).comp (linearMap n)).ker :=
      iSup_le fun z v hv ↦ LinearMap.mem_ker.mpr (h z v hv)
    rw [hsum] at he
    exact LinearMap.ker_eq_top.mp (top_unique he)
  obtain ⟨z, v, hv, hvε⟩ := hdetect
  have hz : z = s := by
    have hh := hFn v []
    rw [Module.End.mem_eigenspace_iff.mp hv, map_smul, Pi.smul_apply, hw₀] at hh
    have he : Fₙ v [] ≠ 0 := fun h ↦ hvε ((hFε (linearMap n v)).symm.trans h)
    exact (smul_left_injective ℂ he) hh
  let A_C : Module.End ℂ (C).V := coactComponent (tangentFunctional B t)
  have hgrade : linearMap n v ∈ A_C.eigenspace z := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := differential_natural t (toComoduleHom (morphism_intertwines n)) v
    change A_C (linearMap n v) = linearMap n (Aₙ v) at h
    exact h.trans (by rw [Module.End.mem_eigenspace_iff.mp hv, map_smul])
  have hlow := (Q.normalizedCoinduced_lowest_grading Z t ht s hs).2.2 z
    (le_of_eq (congrArg Complex.re hz)) (linearMap n v) hgrade
  let z₀ := (ε) (linearMap n v)
  have hJv : J z₀ = linearMap i v := Subtype.val_injective hlow
  let FJ : Hom ℂ B (L).V (H).V :=
    (toComoduleHom (morphism_intertwines p)).comp ⟨gen, by
      change _ = (I).coact.comp gen
      unfold Representations.coact
      rw [Q.oppositeInducedPair_coaction]
      exact Q.oppositeGenerator_rational (L)⟩
  letI := RationalComodule.quotient S
  let K := RationalComodule.kernel ((RationalComodule.quotientMap S).comp FJ)
  have hK (x : (L).V) : x ∈ K ↔ J x ∈ S :=
    Submodule.Quotient.mk_eq_zero S.carrier
  have hKL (x : Q.l) (v : (L).V) (hv₀ : v ∈ K) : (L).action x v ∈ K := by
    apply (hK _).mpr
    have hh := compactLieInducedGenerator_intertwines Q.oppositeParabolic
      ((L).action.comp Q.oppositeLeviProjection) (Q.leviInOpposite x) v
    change (I).action (x : 𝔤) (gen v) =
      gen ((L).action (Q.oppositeLeviProjection (Q.leviInOpposite x)) v) at hh
    rw [Q.oppositeLeviProjection_levi] at hh
    change linearMap p (gen ((L).action x v)) ∈ S
    have h := (morphism_intertwines p).1 (x : 𝔤) (gen v)
    change linearMap p ((I).action (x : 𝔤) (gen v)) = (H).action (x : 𝔤) (J v) at h
    have he := (congrArg (linearMap p) hh.symm).trans h
    exact he.symm ▸ hS (x : 𝔤) (J v) ((hK _).mp hv₀)
  have hzK : z₀ ∈ K := (hK _).mpr (hJv.symm ▸ v.property)
  have htop : K = ⊤ := (hL.2 K hKL).resolve_left
    (fun h ↦ hvε (by
      have hz : z₀ ∈ (⊥ : TauCeti.Subcomodule ℂ B (L).V) := h ▸ hzK
      change z₀ = 0 at hz
      exact hz))
  let q : (H) ⟶ S₀.quotientGK := ofMap S₀.projection S₀.projection_intertwines
  have hinc : Q.oppositeParabolic.incl.comp Q.oppositePair.inclusion =
      Q.ambientPair.inclusion :=
    LieHom.ext fun D ↦ congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔤 ↦ f D)
      Q.levi_inclusion
  have hpq : p ≫ q = 0 := by
    apply RationalInduction.pairInduced_hom_ext Q.oppositeParabolic Q.ambientPair Q.oppositePair
      (Q.inflateOpposite (L)) Q.ambient_preservesBracket Q.oppositePair_adjoint hinc
      Q.ambient_adjoint_differential S₀.quotientGK
    intro x
    change S.carrier.mkQ (J x) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hgen (v : (L).V) : v ∈ K := by
      rw [htop]
      exact TauCeti.Subcomodule.mem_top v
    exact (hK x).mp (hgen x)
  apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := intertwinerToImage_surjective (cmp) y
  apply (Submodule.Quotient.mk_eq_zero S.carrier).mp
  exact LinearMap.congr_fun (congrArg linearMap hpq) x

/-- The compact grading tangent is canonical in the algebraic Cartan pair,
so the ordinary irreducible image requires only the scalar grading on
the inducing coefficient. -/
theorem normalizedOppositeComparisonImage_isIrreducible_of_scalar
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (hZ : Z.IsIrreducible) : (H).IsIrreducible := by
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hC
  exact Q.normalizedOppositeComparisonImage_isIrreducible Z t ht s hs hZ

/-- Scalar grading and finite compact multiplicities of the inducing
module give finite compact multiplicities in normalized coinduction. -/
theorem normalizedCoinduced_finiteCompactMultiplicity
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (hZ : ∀ (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (c : TauCeti.Comodule ℂ B F), letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ B F Z.V))
    (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (c : TauCeti.Comodule ℂ B F) :
    letI := c; letI := (C).coaction; Module.Finite ℂ (Hom ℂ B F (C).V) := by
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hC
  obtain ⟨J, b, w, hb⟩ := LieCochain.exists_eigenbasis_of_spectral_part Q.gradingAction
    {z : ℂ | z.re < 0} Q.oppositeRadical.toSubmodule Q.oppositeRadical_eq_gradingPart
  letI : Finite J := Module.Finite.finite_basis b
  let T : Q.q := LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi
  have hT (v : Z.V) : (Q.normalizedParabolic Z).action T v = s • v := by
    change (L).action (Q.projection T) v = s • v
    rw [Q.projection_levis]
    exact hs v
  have hcoeff (F' : Type u) [AddCommGroup F'] [Module ℂ F'] [FiniteDimensional ℂ F']
      (c' : TauCeti.Comodule ℂ B F') :
      letI := c'; letI := (Q.normalizedParabolic Z).coaction
      Module.Finite ℂ (Hom ℂ B F' (Q.normalizedParabolic Z).V) := by
    unfold normalizedParabolic inflateParabolic
    rw [Representations.inflate_coaction, normalizedLevi_coaction]
    exact finite_hom_twist_of_finiteMultiplicity hB
      ⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩ Z.coaction c' hZ
  letI := c
  letI := (C).coaction
  exact RationalCoinduction.finite_compactHom_of_graded_coinduction Q.q (Q.normalizedParabolic Z)
    Q.ambient_preservesBracket hB Q.isCompl_parabolic_oppositeRadical.symm b w T
    (fun j ↦ (hb j).2) (fun j ↦ (hb j).1) t ht s hT hcoeff F

/-- The ordinary comparison image inherits the finite multiplicities
of the normalized coinduced module. -/
theorem normalizedOppositeComparisonImage_finiteCompactMultiplicity
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (hZ : ∀ (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (c : TauCeti.Comodule ℂ B F), letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ B F Z.V))
    (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (c : TauCeti.Comodule ℂ B F) :
    letI := c; letI := (H).coaction; Module.Finite ℂ (Hom ℂ B F (H).V) := by
  letI := c
  letI := (C).coaction
  letI := (H).coaction
  letI : AddCommGroup (Hom ℂ B F (C).V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B F (H).V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ B F (C).V) :=
    Q.normalizedCoinduced_finiteCompactMultiplicity Z hC hB s hs hZ F c
  let m : (H) ⟶ (C) := ofMap (linearImage (cmp)).inclusion (linearImage (cmp)).inclusion_intertwines
  exact Module.Finite.of_injective (postcompose («U» := F) (toComoduleHom (morphism_intertwines m)))
    (postcompose_injective _ Subtype.val_injective)

end ClassicalFPP.ProperThetaStableParabolic
