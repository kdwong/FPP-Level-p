import ClassicalFPP.TopNilradicalCohomology

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1100000

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "N" => P.k.comap Q.u.incl
local notation "T" => ↥(Q.u) ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "s" => Q.transverseRadicalSection
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "M" => fun a : ℕ ↦ Cochain N (L →ₗ[ℂ] X.V) a

/-- Mixed restriction identifies the highest transverse filtration
term with compact nilradical cochains with values in the transverse
determinant coefficient. -/
def topTransverseCochainEquiv (a : ℕ) : F (a + R) R ≃ₗ[ℂ] (M) a := by
  let A := (mixedCochainRestriction (V := X.V) (N).incl.toLinearMap s a R).comp
    ((E (a + R)).toLinearMap.comp (F (a + R) R).subtype)
  refine LinearEquiv.ofBijective A ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero A).mpr
    intro z hz
    have h := (Q.nilradicalMixedRestriction_eq_zero_iff hB X s
      Q.transverseRadicalSection_mkQ a R z.property).mp hz
    rw [Q.nilradicalCochainFiltration_eq_bot_above hB X _ _ (Nat.lt_succ_self _),
      Submodule.mem_bot] at h
    exact Subtype.ext h
  · intro f
    obtain ⟨z, hz, he⟩ := Q.exists_nilradicalCochain_of_mixedRestriction hB X
      s Q.transverseRadicalSection_mkQ a R f
    refine ⟨⟨z, hz⟩, ?_⟩
    change mixedCochainRestriction (N).incl.toLinearMap s a R (E (a + R) z) = f
    exact he

/-- Extension from the highest transverse filtration term, followed by
inclusion in the full complex of the nilradical. -/
def topTransverseCochainExtension (a : ℕ) : (M) a →ₗ[ℂ] ((J).term (a + R)).V :=
  (F (a + R) R).subtype.comp (Q.topTransverseCochainEquiv hB X a).symm.toLinearMap

theorem topTransverseCochainExtension_mem (a : ℕ) (f : (M) a) :
    Q.topTransverseCochainExtension hB X a f ∈ F (a + R) R :=
  ((Q.topTransverseCochainEquiv hB X a).symm f).property

@[simp]
theorem topTransverseCochainExtension_restrict (a : ℕ) (f : (M) a) :
    mixedCochainRestriction (N).incl.toLinearMap s a R
      (E (a + R) (Q.topTransverseCochainExtension hB X a f)) = f :=
  (Q.topTransverseCochainEquiv hB X a).apply_symm_apply f

set_option maxHeartbeats 2600000 in
/-- The extension commutes with the coboundary, after reindexing the
full cochain degree by the transverse dimension. -/
theorem topTransverseCochainExtension_differential (a : ℕ) (f : (M) a) :
    (E (a + R + 1) ((J).d (a + R) (Q.topTransverseCochainExtension hB X a f))).domDomCongr
        (finCongr (Nat.add_right_comm a 1 R).symm) =
      E (a + 1 + R) (Q.topTransverseCochainExtension hB X (a + 1)
        (differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
          (LieAlgebra.ad ℂ N).toLinearMap a f)) := by
  let z := Q.topTransverseCochainExtension hB X a f
  let δ : (M) a →ₗ[ℂ] (M) (a + 1) :=
    differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
      (LieAlgebra.ad ℂ N).toLinearMap a
  let z' := Q.topTransverseCochainExtension hB X (a + 1) (δ f)
  let e := E (a + 1 + R)
  let g := (E (a + R + 1) ((J).d (a + R) z)).domDomCongr
    (finCongr (Nat.add_right_comm a 1 R).symm)
  have hg : e.symm g ∈ F (a + 1 + R) R := by
    change e (e.symm g) ∈ transverseCochainFiltration (N).toSubmodule (a + 1 + R) R
    rw [e.apply_symm_apply]
    exact domDomCongr_mem_transverseCochainFiltration (N).toSubmodule _
      (Q.nilradicalDifferential_mem_filtration hB X _ _
        (Q.topTransverseCochainExtension_mem hB X a f))
  have hz' : z' ∈ F (a + 1 + R) R :=
    Q.topTransverseCochainExtension_mem hB X _ _
  suffices hh : (⟨e.symm g, hg⟩ : F (a + 1 + R) R) = ⟨z', hz'⟩ by
    exact (e.apply_symm_apply g).symm.trans
      (congrArg (fun t : F (a + 1 + R) R ↦ e t.val) hh)
  apply (Q.topTransverseCochainEquiv hB X (a + 1)).injective
  let restr := mixedCochainRestriction (V := X.V) (N).incl.toLinearMap s (a + 1) R
  change restr (e (e.symm g)) = restr (e z')
  have h₁ : restr g = δ
      (mixedCochainRestriction (N).incl.toLinearMap s a R (E (a + R) z)) :=
    Q.nilradicalDifferential_mixedRestriction hB X s Q.transverseRadicalSection_mkQ a R
      (Q.topTransverseCochainExtension_mem hB X a f)
  have h₂ : restr (e z') = δ f :=
    Q.topTransverseCochainExtension_restrict hB X (a + 1) (δ f)
  have h₃ : restr g = δ f :=
    h₁.trans (congrArg (fun w : (M) a ↦ δ w) (Q.topTransverseCochainExtension_restrict hB X a f))
  exact (congrArg (fun w ↦ restr w) (e.apply_symm_apply g)).trans (h₃.trans h₂.symm)

end ClassicalFPP.ProperThetaStableParabolic
