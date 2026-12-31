import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizesGenerators
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalCompactGKModule

/-! The normalizer of the even row algebra preserves the two tensor factors. -/
noncomputable section
open Module Langlands.RealCoveringGroups LieAlgebra WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.TwoRows
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B) (P : TopProjection A u) (hu : u ≠ 0)
local notation "V" => cyclic A u
local notation "X" => cyclic B u
local notation "f" => multiply A B u


attribute [local instance 100] LieRing.ofAssociativeRing
variable {g I J : Type} [LieRing g] [LieAlgebra ℂ g]


open RationalComodule
variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]
  {P : GKCoordinates H g} (R : P.Presentation) (hc : ∀ x : H, x*x = x → x = 0 ∨ x = 1)
  (d : g →ₗ⁅ℂ⁆ End ℂ M) (L : I → I → g) (K : J → J → g)
  (rows : TwoRows (operators d L) (operators d K))
  (span : Submodule.span ℂ (Set.range (fun i : I × I ↦ L i.1 i.2) ∪
    Set.range (fun j : J × J ↦ K j.1 j.2)) = ⊤)

local notation "A₁" => operators d L

include rows span in
theorem first_stable (x y : g) (hy : d y ∈ (A₁)) : d ⁅x,y⁆ ∈ (A₁) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (fun i : I × I ↦ L i.1 i.2) ∪
      Set.range (fun j : J × J ↦ K j.1 j.2)) := by rw [span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · rw [d.map_lie,Ring.lie_def]
      exact (A₁).sub_mem ((A₁).mul_mem (mem _ _ _ _) hy) ((A₁).mul_mem hy (mem _ _ _ _))
    have he : d y * d (K i j) = d (K i j) * d y :=
      LinearMap.ext (rows.commute _ hy _ (mem d K i j))
    rw [d.map_lie,Ring.lie_def,he,sub_self]
    exact (A₁).zero_mem
  | zero => rw [zero_lie,map_zero]; exact (A₁).zero_mem
  | add a b _ _ ha hb => rw [add_lie,map_add]; exact (A₁).add_mem ha hb
  | smul c a _ ha => rw [smul_lie,map_smul]; exact (A₁).smul_mem ha c

include R rows span hc in
theorem preserves_first [FiniteDimensional ℂ g] (p : H →ₐ[ℂ] ℂ) (x : g)
    (hx : d x ∈ (A₁)) : d (atPoint p P.adjoint x) ∈ (A₁) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ H) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := P.adjoint
  let V₀ := (A₁).toSubmodule.comap d.toLinearMap
  have hV (D : AlgebraicGroupLieAlgebra ℂ H) (y : g) (hy : y ∈ V₀) :
      lieAction (B := H) g D y ∈ V₀ := by
    rw [show lieAction (B := H) g D y = ⁅P.inclusion D,y⁆ from R.adjoint_differential D y]
    exact first_stable d L K rows span _ _ hy
  let U := lieStableSubcomoduleOfConnected R.separates hc V₀ hV
  exact U.rid_lTensor_coact_mem p.toLinearMap (show x ∈ U from hx)

#print axioms preserves_first
end ClassicalFPP.SectionSeven.TwoRows
