import ClassicalFPP.SectionEightOrdinarySpectrum
import ClassicalFPP.PairedCentralReflections

/-! Weyl invariance under permutations and individual sign changes of the plane parameters. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1) (t : ℂ)
local notation "I" => Fin (r+1)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "d" k:arg => unpairedSlot hd k
local notation "μ₀" y:arg => T.ordinaryParameter hd t y
local notation "π₀" => T.ordinaryCartan
local notation "J₀" => I ⊕ (I ⊕ Fin δ)
local notation "χ" y:arg => T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t y)

include hδ in
theorem parameter_permutation (σ : Equiv.Perm I) (y : I → ℝ) :
    χ y = χ (y ∘ σ) := by
  let p : Equiv.Perm (J₀) := σ.sumCongr (σ.sumCongr (Equiv.refl _))
  let u := (residualOrdering hd).symm.trans (p.trans (residualOrdering hd))
  apply (π₀).central_permutation T.basis T.root_range u
  intro i
  obtain ⟨k,rfl⟩ := (residualOrdering hd).surjective i
  have hu : u (residualOrdering hd k) = residualOrdering hd (p k) := by
    simp [u]
  rw [hu]
  rcases k with j|j|k
  · change T.basis.repr (μ₀ (y ∘ σ)) (b j) = T.basis.repr (μ₀ y) (b (σ j))
    rw [T.parameter_second,T.parameter_second,Function.comp_apply]
  · change T.basis.repr (μ₀ (y ∘ σ)) (a j) = T.basis.repr (μ₀ y) (a (σ j))
    rw [T.parameter_first,T.parameter_first,Function.comp_apply]
  change T.basis.repr (μ₀ (y ∘ σ)) (d k) = T.basis.repr (μ₀ y) (d k)
  rw [T.parameter_unpaired hd hδ,T.parameter_unpaired hd hδ]

include hδ in
theorem parameter_reflection (i : I) (y : I → ℝ) :
    χ y = χ (fun j ↦ if j = i then -y j else y j) := by
  have h : residualOrdering hd (.inr (.inl i)) ≠ residualOrdering hd (.inl i) :=
    (residualOrdering hd).injective.ne (by simp)
  obtain ⟨ν,hν,hc⟩ := (π₀).central_signed_swap T.basis T.root_range _ _ h (μ₀ y)
  refine hν.trans (congrArg (π₀).centralCharacter (T.basis.repr.injective ?_))
  apply Finsupp.ext
  intro j
  obtain ⟨k,rfl⟩ := (residualOrdering hd).surjective j
  have he (u : Fin n) : T.basis.repr ν u =
      if u = residualOrdering hd (.inr (.inl i)) then
        -T.basis.repr (μ₀ y) (residualOrdering hd (.inl i))
      else if u = residualOrdering hd (.inl i) then
        -T.basis.repr (μ₀ y) (residualOrdering hd (.inr (.inl i)))
      else T.basis.repr (μ₀ y) u := hc u
  refine (he (residualOrdering hd k)).trans ?_
  simp only [(residualOrdering hd).injective.eq_iff]
  rcases k with j|j|k
  · simp only [residualOrdering_first,residualOrdering_second,T.parameter_first,T.parameter_second]
    by_cases hj : j = i <;> simp [hj] <;> ring
  · simp only [residualOrdering_first,residualOrdering_second,T.parameter_first,T.parameter_second]
    by_cases hj : j = i <;> simp [hj] <;> ring
  simp [residualOrdering_unpaired,T.parameter_unpaired hd hδ]

end ClassicalFPP.SectionEight.DiagonalChamber
