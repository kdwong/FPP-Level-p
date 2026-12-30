import AlgebraicFPP.AngularMatchings
import AlgebraicFPP.AngularDegreeSeparation
import AlgebraicFPP.TypeARealParameters

/-! Diagonal representatives for the real and quaternionic angular factors. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)}
  {I L : Type} [Fintype I] {d : I → L} {kind : L → FactorKind} {f : Bool → I → ι}

namespace DiagonalRepresentation
variable [DecidableEq ι] (M : DiagonalRepresentation C ι)

/-- On each nonzero angular eigenspace retain the prescribed degree.
The zero eigenspace can be ordered after the residual factors are chosen.
Every equality here is a difference of diagonal coordinates. -/
def HasMatching (d : I → L) (kind : L → FactorKind) (f : Bool → I → ι)
    (a : ι → ℝ) (ξ : Module.Dual ℂ C.h) : Prop :=
  ∃ σ : Equiv.Perm ι, (∀ i, a (σ i) = a i) ∧
    ∀ v, M.IsDiagonalParameter ξ v → Matched d kind f (v ∘ σ)

theorem hasMatching_of_diagonal {ξ : Module.Dual ℂ C.h} {v : ι → ℝ}
    (hv : M.IsDiagonalParameter ξ v) (σ : Equiv.Perm ι)
    (hg : ∀ i, a (σ i) = a i) (h : Matched d kind f (v ∘ σ)) :
    M.HasMatching d kind f a ξ := by
  obtain ⟨hd,r,hr,hh⟩ := h
  refine ⟨σ,hg,fun w hw ↦ ⟨?_,r,hr,?_⟩⟩
  · intro i
    exact (M.diagonal_difference hw hv _ _).trans (hd i)
  · intro i j
    exact (M.diagonal_difference hw hv _ _).trans
      ((hh i j).trans (M.diagonal_difference hv hw _ _))

theorem matched_parameter (Λ : (I → ℝ) → ι → ℝ)
    (S : ∀ u, SymmetricExponents d u → AngularLists d u kind (Λ u) a)
    (hf : ∀ u hu, (S u hu).slot = f)
    (hd : ∀ u hu, (S u hu).data.DistinctDegrees)
    (H : C.h)
    (F : ∀ u hu, Angular P C (S u hu).data)
    (hH : ∀ u hu, (F u hu).H₀ = H)
    (he : ∀ u hu, (F u hu).e = M.e)
    (hx : ∀ u hu i, (F u hu).character i = (Λ u i : ℂ))
    (ξ : Module.Dual ℂ C.h) (η : C.DominantRealParameter)
    (hc : C.centralCharacter ξ = η.centralCharacter)
    (h : M.HasMatching d kind f a ξ) :
    ∃ u, ∃ hu : SymmetricExponents d u, ∃ G : Angular P C (S u hu).data,
      G.H₀ = H ∧ G.parameter = ξ := by
  obtain ⟨v,hv⟩ := M.real_coordinates ξ η hc
  obtain ⟨σ,hg,hm⟩ := h
  obtain ⟨u,hu,c,ht⟩ := (hm v hv).spectrum Λ S hf
  refine ⟨u,hu,(F u hu).reorderGrade (hd u hu) hg,hH u hu,
    (F u hu).reorderGrade_parameter (hd u hu) hg ξ ?_⟩
  intro α i j hij hα
  rw [he] at hα
  have hti : v (σ i) = Λ u i + c := ht i
  have htj : v (σ j) = Λ u j + c := ht j
  rw [hv α _ _ (σ.injective.ne hij) hα,hti,htj,Complex.ofReal_add,Complex.ofReal_add,
    add_sub_add_right_eq_sub,hx,hx]

end DiagonalRepresentation
end ClassicalFPP.SectionNine
