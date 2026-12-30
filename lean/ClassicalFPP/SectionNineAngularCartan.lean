import ClassicalFPP.SectionNineSeparation
import ClassicalFPP.InfinitesimalCharacter

/-! Type A roots, their coroots, and the angular and infinitesimal parameters. -/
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


structure Angular (P : CartanPair A₀ g₀) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (D : SpectralData Λ a κ) where
  H₀ : C.h
  e : ι → Module.Dual ℂ C.h
  coroot : ∀ α i j, i ≠ j → C.rootSystem.root α = e i - e j →
    ∀ k, C.rootSystem.coroot' α (e k) =
      (if k = i then 1 else 0) - (if k = j then 1 else 0)
  roots : ∀ α, ∃ i j, i ≠ j ∧ C.rootSystem.root α = e i - e j
  differences : ∀ i j, i ≠ j → ∃ α, C.rootSystem.root α = e i - e j
  character : ι → ℂ
  shift : ℝ
  exponents : ∀ i, (character i).re = Λ i + shift
  center : ℝ
  grades : ∀ i, (e i H₀).re = a i + center
  compact : ∀ z : ι → ℝ,
    (∀ k b i j, z (D.index k (!b) i) = -z (D.index k b j)) →
    (∀ k b i, (D.factor k).kind = .real ∨ (D.factor k).kind = .quaternionic →
      z (D.index k b i) = 0) →
    ∃ (H : C.h) (T : P.kReal) (s : ℂ), (H : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (T : g₀) ∧
      ∀ i, e i H = (z i : ℂ) + s

namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} (F : Angular P C D)

def parameter : Module.Dual ℂ C.h := ∑ i, F.character i • F.e i

theorem parameter_coroot (α : C.h.root) (i j : ι) (hij : i ≠ j)
    (hr : C.rootSystem.root α = F.e i - F.e j) :
    C.rootSystem.coroot' α F.parameter = F.character i - F.character j := by
  rw [parameter,map_sum]
  simp only [map_smul,F.coroot α i j hij hr,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  simp [mul_ite]

end Angular
end ClassicalFPP.SectionNine
