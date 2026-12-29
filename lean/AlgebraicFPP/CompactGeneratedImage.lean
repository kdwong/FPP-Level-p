import SharedGK.Modules.Basic
import AlgebraicFPP.CompactGeneratedSource
import AlgebraicFPP.CompactImageMultiplicity

noncomputable section
namespace ClassicalFPP.Representations

open CategoryTheory RationalComodule
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

theorem exists_joint_image_factorization {W I : Representations.{u} P} (m : W ⟶ I) :
    ∃ (Y : Representations.{u} P) (q : W ⟶ Y) (i : Y ⟶ I),
      Function.Surjective (linearMap q) ∧ Function.Injective (linearMap i) ∧
      q ≫ i = m :=
  ⟨intertwinerImage m,intertwinerToImage m,
    ofMap (linearImage m).inclusion (linearImage m).inclusion_intertwines,
    intertwinerToImage_surjective m,Subtype.val_injective,hom_ext rfl⟩

theorem injective_compact_postcomposition (hs : Function.Surjective P.inclusion)
    (T X Y : Representations.{u} P) (q : X ⟶ Y)
    (h : Function.Injective (fun j : T ⟶ X ↦ j ≫ q)) :
    letI := T.coaction
    letI := X.coaction
    letI := Y.coaction
    Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines q))) := by
  letI := T.coaction
  letI := X.coaction
  letI := Y.coaction
  let e := fullCompactHomEquiv hs T X
  intro u v huv
  apply e.symm.injective
  apply h
  exact hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun huv x)

end ClassicalFPP.Representations


set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CartanPair

open ClassicalFPP.Representations

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hreal : P.AdjointDefinedOverReal)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation hreal
local notation "γK" => P.compactLiePairConjugation hA hreal
local notation "D" => restrictedHermitianDualFunctor γ hA P.preservesBracket
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

variable {W I S X : Representations.{u} P.pairCoordinates}
  (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]

local notation "M" Y => (T ⟶ (R).obj Y)
local notation "ev" => restrictedHermitianEvaluation W γ hA P.preservesBracket

/-- A generating family of compact types detects a comparison quotient
whenever each of its full multiplicity spaces maps injectively. -/
theorem generated_by_injective_multiplicities
    {G Y : Representations.{u} P.pairCoordinates} (q : G ⟶ Y)
    {ι : Type*} (T : ι → Representations.{u} (P.compactLiePair hA))
    (hfin : ∀ n, FiniteDimensional ℂ (T n).V)
    (b : ∀ n, (T n).InvariantHermitianForm γK) (hb : ∀ n, (b n).toForm.Nondegenerate)
    (hs : ∀ n, letI := (T n).coaction
      ∀ N : TauCeti.Subcomodule ℂ A (T n).V, N = ⊥ ∨ N = ⊤)
    (hqT : ∀ n, Function.Injective (fun j : T n ⟶ (R).obj G ↦ j ≫ (R).map q))
    (hspan : Submodule.span ℂ (Set.range fun d : U × (Σ n, (T n ⟶ (R).obj G) × (T n).V) ↦
      ρ G.action d.1 (linearMap d.2.2.1 d.2.2.2)) = ⊤) :
    P.ComparisonGeneratedByCompactTypes hreal hA q := by
  let S := Set.range fun d : Σ n, (T n ⟶ (R).obj G) × (T n).V ↦ linearMap d.2.1 d.2.2
  refine ⟨S, ?_, ?_⟩
  · apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, n, j, t⟩, rfl⟩
    exact Submodule.subset_span ⟨(u, ⟨linearMap j t, ⟨n, j, t⟩, rfl⟩), rfl⟩
  · rintro _ ⟨⟨n, j, t⟩, rfl⟩
    refine ⟨T n, hfin n, j, b n, t, rfl, hb n, hs n, ?_⟩
    exact injective_compact_postcomposition (P.compactLiePair_full hA) (T n)
      ((R).obj G) ((R).obj Y) ((R).map q) (hqT n)

end ClassicalFPP.CartanPair
