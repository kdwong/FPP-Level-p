import AlgebraicFPP.WeightCartan
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A compact Cartan subalgebra has a basis on which all rational
highest weights take integral values. No covering torus is required. -/
noncomputable section
open Module LieAlgebra
open scoped TensorProduct
namespace ClassicalFPP.WeightLattice
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

/-- A Cartan element is integral if every highest weight of a rational
compact type takes an integral value on it. -/
def integralElements : Set D.h :=
  {Y | ∀ (τ : CompactType A₀) (μ : Dual ℂ D.h), D.IsHighestWeight τ μ →
    ∃ n : ℤ, μ Y = (n : ℂ)}

local notation "J" => P.compactTangentEquiv.toLieHom.comp D.h.incl

/-- A Cartan element is a complex linear combination of integral ones.
The possible remainder annihilates every rational highest weight and
is thus integral as well. -/
theorem span_integralElements : Submodule.span ℂ (integralElements D) = ⊤ := by
  classical
  apply top_unique
  intro H _
  obtain ⟨W, hW, hs⟩ := tangent_support ((J) H)
  letI : Module.Finite ℤ W := Module.Finite.of_fg hW
  let b := Module.Free.chooseBasis ℤ W
  let ι := Module.Free.ChooseBasisIndex ℤ W
  letI : Fintype ι := Fintype.ofFinite _
  let f : ℤ →ₗ[ℤ] ℂ := LinearMap.toSpanSingleton ℤ ℂ 1
  have hf (n : ℤ) : f n = n := by simp [f]
  choose Y hY using fun i : ι ↦ cartan_change D H hs (f.comp (b.coord i))
  have hi (i : ι) : Y i ∈ integralElements D := by
    intro τ μ hμ
    obtain ⟨ha,he⟩ := hY i τ μ hμ
    exact ⟨_, he.trans (hf _)⟩
  let U := ∑ i : ι, (b i : ℂ) • Y i
  have hu : U ∈ Submodule.span ℂ (integralElements D) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hi i))
  have hr : H - U ∈ integralElements D := by
    intro τ μ hμ
    obtain ⟨_, h₀⟩ := cartan_change D H hs 0
    obtain ⟨ha,_⟩ := h₀ τ μ hμ
    let a : W := ⟨μ H,ha⟩
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, map_sub, sub_eq_zero]
    change (a : ℂ) = μ (∑ i : ι, (b i : ℂ) • Y i)
    have he : ∑ i : ι, (b.repr a i : ℤ) • (b i : ℂ) = (a : ℂ) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg W.subtype (b.sum_repr a)
    refine he.symm.trans ?_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hw : μ (Y i) = (b.repr a i : ℂ) := by
      obtain ⟨_,ht⟩ := hY i τ μ hμ
      exact ht.trans (hf _)
    rw [map_smul, hw, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, smul_eq_mul, mul_comm]
  have := Submodule.add_mem _ (Submodule.subset_span (R := ℂ) hr) hu
  rwa [sub_add_cancel] at this

/-- A single complex basis works for the highest weights of all compact types. -/
theorem exists_integral_basis :
    ∃ (s : Set D.h) (b : Basis s ℂ D.h), ∀ i, b i ∈ integralElements D := by
  obtain ⟨s, hs, hspan, hlin⟩ := exists_linearIndependent ℂ (integralElements D)
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → D.h)) := by
    rw [Subtype.range_coe, hspan, span_integralElements]
  exact ⟨s, Basis.mk hlin htop, fun i ↦ by rw [Basis.mk_apply]; exact hs i.property⟩

end ClassicalFPP.WeightLattice
