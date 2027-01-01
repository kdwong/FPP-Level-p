import SharedGK.Modules.Basic
import AlgebraicFPP.RealTwoData

/-! Proposition 9.2 for the full orthogonal group in dimension two. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine

open Matrix SectionSix SectionNine.TypeBD Rows TypeC TypeBD.Matrices

namespace RealTwo

/-- An admissible diagram with a second column must have zero second
row. Its circle degree is therefore at least two. -/
theorem no_planes {μ : Fin 2 → ℕ} (hm : Admissible 2 μ) (hk : circleDegree μ < 2) :
    column μ 2 = 0 := by
  by_contra hn
  have h₀ : 2 ≤ μ 0 := (below_column hm.1 2 0).mp (Nat.pos_of_ne_zero hn)
  have h₁ : μ 1 = 0 := by
    by_contra h
    have hc : 1 < column μ 1 := (below_column hm.1 1 1).mpr (Nat.pos_of_ne_zero h)
    have := hm.2
    omega
  rw [circleDegree,h₁,Nat.sub_zero] at hk
  exact hk.not_ge h₀

end RealTwo

open RealTwo

/-- Vogan's two-dimensional correspondence in the character
coordinates of Proposition 5.17 and (5.18)–(5.23). For a discrete plane
Theorems 6.18(b) and 6.19(b) apply to the same angular character.
See the catalogue of external results, 12(c). -/
axiom External.real_two_correspondence : RealTwo.Correspondence

/-- The full two-dimensional assertion. The degree of the chosen
lowest type and all character values are computed for O(2).
The two entries may be translated by any common real number. -/
theorem proposition92_real_two
    {g A : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing A] [HopfAlgebra ℝ A]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (P : CartanPair A g) (K : CompactRealization A)
    (hr : P.AdjointDefinedOverReal) (D : CompactWeightData P) (C : TypeBD.Matrices D 1 false)
    (d : RealTwo.Defining A) (hd : RealTwo.Coordinates K.linearlyReductive C d hr) :
    let ha := K.linearlyReductive
    letI := ambientPresentation P ha
    ∃ T : OrthogonalTypes (ambientPresentation P ha) (tangent D) 2,
      Labels ha d T ∧
      ∀ (X : HC.{0} (ambient P ha)), Simple X →
      ∀ B : (inCoordinates (ambientPresentation P ha) X).InvariantHermitianForm
        (P.pairCoordinatesConjugation hr), B.toForm.Nondegenerate →
      ∀ η : C.fullCartan.DominantRealParameter,
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperLeftWeaklyGood ha X →
      ∀ (μ : Fin 2 → ℕ) (hm : Admissible 2 μ), Lowest ha T X μ →
      (∃ v ∈ (T.label μ).isotypic (inCoordinates (ambientPresentation P ha) X).coaction,
        0 < (B.toForm v v).re) →
      ∃ (u : Fin (2 - column μ 2) → ℝ) (ξ : Module.Dual ℂ C.fullCartan.h),
        HasInfinitesimalCharacter X.obj.lieAction (C.fullCartan.centralCharacter ξ) ∧
        C.HasSpectrum (by decide : 2 = 2*1 + false.toNat) hm u ξ ∧
        ∀ (Λ : Fin 2 → ℝ) (e : Fin 2 ≃ RealTwo.Axis) (c : ℝ),
        (∀ i, Λ i = realSpectrum (by decide : 2 = 2*1 + false.toNat) hm u (e i) + c) →
        Antitone Λ → 1 < Λ 0 - Λ 1 →
        ∃ θ, TensorNeighbor (tangent D) (T.label μ) θ ∧
          ∃ v ∈ θ.isotypic (inCoordinates (ambientPresentation P ha) X).coaction,
            (B.toForm v v).re < 0 := by
  let ha := K.linearlyReductive
  let _ := ambientPresentation P ha
  obtain ⟨T,hT,h⟩ := External.real_two_correspondence P K hr D C d hd
  refine ⟨T,hT,?_⟩
  intro X hX B hB η hη hno μ hm hl hp
  obtain ⟨lines,plane⟩ := h X hX ⟨B,hB⟩ η hη μ hm hl
  have hk : circleDegree μ < 2 := lt_of_not_ge fun h₂ ↦
    hno (proper_of_plane ha X h₂ hX (plane h₂))
  obtain ⟨u,ξ,hχ,hsp,Y,hY⟩ := lines hk
  refine ⟨u,ξ,hχ,hsp,?_⟩
  intro Λ e c he hΛ hgap
  exact proposition92_real_lines (ambientPresentation P ha)
    (by decide : 2 = 2*1 + false.toNat) hm (no_planes hm hk) T X B hB hp hY
    Λ e c he hΛ (0 : Fin 1) hgap

end ClassicalFPP.ABPTV
