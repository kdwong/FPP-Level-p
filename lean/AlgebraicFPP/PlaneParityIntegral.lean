import ClassicalFPP.SectionSevenComponents
import ClassicalFPP.SectionSevenOrientationIntegral

/-! Lemma 7.5. The determinant involution on the signed tensor basis
and its preservation under regular plane intertwiners. -/

noncomputable section
open Module Representation MeasureTheory Matrix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven.Orientation

variable {ι β γ V Z : Type} [Fintype ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  (b : Basis ((ι → ℤˣ) × β) ℂ V) (c : Basis ((ι → ℤˣ) × γ) ℂ Z)

def sector (s : ι → ℤˣ) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun j ↦ b (s,j))

def parityOp : End ℂ V :=
  b.constr ℂ fun a ↦ signValue (parity a.1) • b a

theorem parityOp_basis (s : ι → ℤˣ) (j : β) :
    parityOp b (b (s,j)) = signValue (parity s) • b (s,j) := by
  simp [parityOp]

theorem parityOp_sector {s : ι → ℤˣ} {v : V} (hv : v ∈ sector b s) :
    parityOp b v = signValue (parity s) • v := by
  have h : sector b s ≤ (parityOp b).eigenspace (signValue (parity s)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact End.mem_eigenspace_iff.mpr (parityOp_basis b s j)
  exact End.mem_eigenspace_iff.mp (h hv)

/-- Each component reverses precisely the planes specified by its
individual determinant signs. Their product gives the twisting character. -/
def ofPlaneBasis {P : Type} [Group P] (χ : P →* ℤˣ) (ρ : Representation ℂ P V)
    (h : ∀ g, ∃ t, parity t = χ g ∧ ∀ s j, ρ g (b (s,j)) ∈ sector b (s * t)) :
    Orientation χ ρ where
  op := parityOp b
  square := by
    apply b.ext
    rintro ⟨s,j⟩
    rw [End.mul_apply,parityOp_basis,map_smul,parityOp_basis,smul_smul,signValue_square,
      one_smul,End.one_apply]
  twist g := by
    obtain ⟨t,ht,hh⟩ := h g
    have e : (parityOp b).comp (ρ g) = signValue (χ g) • (ρ g).comp (parityOp b) := by
      apply b.ext
      rintro ⟨s,j⟩
      rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        parityOp_sector b (hh s j),parityOp_basis,map_smul,smul_smul,
        parity_product,ht,signValue_mul,mul_comm]
    exact LinearMap.congr_fun e

theorem parityOp_permutation (L : V →ₗ[ℂ] Z) (p : Equiv.Perm ι)
    (h : ∀ s j, L (b (s,j)) ∈ sector c (s ∘ p)) :
    ∀ v, L (parityOp b v) = parityOp c (L v) := by
  have e : L.comp (parityOp b) = (parityOp c).comp L := by
    apply b.ext
    rintro ⟨s,j⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,parityOp_basis,map_smul,
      parityOp_sector c (h s j),parity_permute]
  exact LinearMap.congr_fun e

variable [DecidableEq ι] {U W Ω : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]

local notation "G" => GL (Fin 2 × ι) ℝ

/-- A plane permutation followed by a real vector root group. The
coefficient map need only permute the signed tensor spaces. Regularity
is required solely at the point of specialization, which may be zero. -/
theorem preserves_plane_exchange
    (μ : Measure Ω) (R : End ℂ U) (D : End ℂ W)
    (E : ℝ → (G) → U →ₗ[ℂ] V) (F : ℂ → (G) → W →ₗ[ℂ] Z)
    (hE : ∀ s, Induces detSign (E s) (parityOp b) R)
    (hF : ∀ s, Induces detSign (F s) (parityOp c) D)
    (p : Equiv.Perm ι) (u : Ω → (G)) (hu : ∀ x y, u (x+y) = u x * u y)
    (L : ℝ → Ω → V →ₗ[ℂ] Z) (hL : ∀ r n s j, L r n (b (s,j)) ∈ sector c (s ∘ p))
    (A : ℂ → U →ₗ[ℂ] W)
    (hint : ∀ r : ℝ, 0 < r → ∀ (g : G) (φ : Dual ℂ Z) v,
      φ (F r g (A r v)) = ∫ n, φ (L r n (E r
        (permutationGL (Equiv.prodCongrRight (fun _ : Fin 2 ↦ p)) * u n * g) v)) ∂μ)
    (mer : ∀ g (φ : Dual ℂ Z) v,
      MeromorphicOn (fun s ↦ φ (F s g (A s v))) Set.univ)
    (z : ℂ) (reg : ∀ g (φ : Dual ℂ Z) v,
      ContinuousAt (fun s ↦ φ (F s g (A s v))) z)
    (sep : ∀ a b, (∀ g, F z g a = F z g b) → a = b)
    {ε : ℂ} {v : U} (hv : v ∈ R.eigenspace ε) :
    A z v ∈ D.eigenspace ε :=
  preserves detSign μ E F hE hF
    (fun n ↦ permutationGL (Equiv.prodCongrRight (fun _ : Fin 2 ↦ p)) * u n)
    (fun n ↦ plane_exchange_positive u hu n p)
    L (fun r n ↦ parityOp_permutation b c (L r n) p (hL r n))
    A hint mer z reg sep hv

#print axioms ofPlaneBasis
#print axioms preserves_plane_exchange

end ClassicalFPP.SectionSeven.Orientation
