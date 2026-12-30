import ClassicalFPP.OppositeInducedLeviPieces

/-! The Levi action on products of opposite nilradical vectors.
The roots of the opposite nilradical are negatives of the roots of the
nilradical. Dualizing the resulting finite-dimensional spaces therefore
gives exactly the positive shifts in the central-character comparison. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Pointwise TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The image of the opposite nilradical in the ambient enveloping algebra. -/
def oppositeGenerators : Submodule ℂ U :=
  (((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.oppositeRadical.incl).toLinearMap).range

/-- The span of nonempty opposite nilradical products of length at most `n`. -/
def oppositeProducts : ℕ → Submodule ℂ U
  | 0 => ⊥
  | n + 1 => Q.oppositeGenerators ⊔
      Q.oppositeGenerators * oppositeProducts n

private theorem oppositeGenerators_fg : Q.oppositeGenerators.FG :=
  Module.Finite.iff_fg.mp (Module.Finite.range _)

instance oppositeProducts_finite (n : ℕ) :
    Module.Finite ℂ (Q.oppositeProducts n) := by
  apply Module.Finite.of_fg
  induction n with
  | zero => exact Submodule.fg_bot
  | succ n ih =>
    exact Q.oppositeGenerators_fg.sup (Q.oppositeGenerators_fg.mul ih)

omit [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem opposite_lie_mul (x y z : U) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem lie_oppositeGenerators_mem
    (x : Q.l) {y : U} (hy : y ∈ Q.oppositeGenerators) :
    ⁅ι (x : 𝔤), y⁆ ∈ Q.oppositeGenerators := by
  obtain ⟨v, rfl⟩ := hy
  let v' : Q.oppositeRadical := ⟨_, Q.lie_mem_oppositeRadical x v⟩
  refine ⟨v', ?_⟩
  change ι (v' : 𝔤) = ⁅ι (x : 𝔤), ι (v : 𝔤)⁆
  rw [← (ι : 𝔤 →ₗ⁅ℂ⁆ U).map_lie]

theorem lie_oppositeProducts_mem (n : ℕ)
    (x : Q.l) {y : U} (hy : y ∈ Q.oppositeProducts n) :
    ⁅ι (x : 𝔤), y⁆ ∈ Q.oppositeProducts n := by
  induction n generalizing y with
  | zero =>
    have h : y = 0 := hy
    simp [h, oppositeProducts]
  | succ n ih =>
    let R := Q.oppositeGenerators
    let S := Q.oppositeProducts n
    have hproduct (v : U) (hv : v ∈ R * S) : ⁅ι (x : 𝔤), v⁆ ∈ R * S := by
      induction hv using Submodule.mul_induction_on' with
      | mem_mul_mem r hr s hs =>
        rw [opposite_lie_mul]
        exact Submodule.add_mem _ (Submodule.mul_mem_mul (Q.lie_oppositeGenerators_mem x hr) hs)
          (Submodule.mul_mem_mul hr (ih hs))
      | add r _ s _ hr hs =>
        rw [lie_add]
        exact Submodule.add_mem _ hr hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Q.lie_oppositeGenerators_mem x hu))
      (Submodule.mem_sup_right (hproduct v hv))

/-- The finite space of nonempty bounded-length nilradical products carries
the adjoint action of the Levi algebra. -/
def oppositeProductsAction (n : ℕ) :
    Q.l →ₗ⁅ℂ⁆ Module.End ℂ (Q.oppositeProducts n) :=
  let F := (LieAlgebra.ad ℂ U).comp ((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.l.incl)
  { toFun := fun x ↦ (F x).restrict (fun _ hy ↦ Q.lie_oppositeProducts_mem n x hy)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_add x y) w.val
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_smul c x) w.val
    map_lie' := by
      intro x y
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_lie x y) w.val }

@[simp] theorem oppositeProductsAction_apply (n : ℕ)
    (x : Q.l) (y : Q.oppositeProducts n) :
    ((Q.oppositeProductsAction n x y : Q.oppositeProducts n) : U) =
      ⁅ι (x : 𝔤), (y : U)⁆ := rfl

private def oppositeWeightVectors (n : ℕ) : Set U :=
  {y | y ∈ Q.oppositeProducts n ∧
    ∃ roots : List Q.RadicalRoot, roots ≠ [] ∧ roots.length ≤ n ∧
      ∀ H : Q.C.h, ⁅ι (H : 𝔤), y⁆ = -(Q.radicalWordWeight roots H) • y}

private theorem oppositeGenerators_le_span_weights (n : ℕ) :
    Q.oppositeGenerators ≤ Submodule.span ℂ (Q.oppositeWeightVectors (n + 1)) := by
  let f := ((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.oppositeRadical.incl).toLinearMap
  let S : Set Q.oppositeRadical := {x | ∃ β : Module.Dual ℂ Q.C.h,
    (β Q.grading).re < 0 ∧ (x : 𝔤) ∈ rootSpace Q.C.h (β : Q.C.h → ℂ)}
  have hS : ⊤ ≤ Submodule.span ℂ S :=
    ParabolicPBW.root_vectors_span_subalgebra Q.C.h Q.oppositeRadical {β | (β Q.grading).re < 0} (by
      rw [Q.oppositeRadical_eq_gradingPart, Q.gradingPart_eq_rootSum]
      rfl)
  have hf : Submodule.span ℂ S ≤ (Submodule.span ℂ (Q.oppositeWeightVectors (n + 1))).comap f := by
    apply Submodule.span_le.mpr
    rintro x ⟨β, hβ, hx⟩
    by_cases hx₀ : (x : 𝔤) = 0
    · change ι (x : 𝔤) ∈ Submodule.span ℂ (Q.oppositeWeightVectors (n + 1))
      rw [hx₀, map_zero]
      exact Submodule.zero_mem _
    have hb : rootSpace Q.C.h (β : Q.C.h → ℂ) ≠ ⊥ := by
      intro he
      rw [he, LieSubmodule.mem_bot] at hx
      exact hx₀ hx
    let w : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨β, hb⟩
    have hw : w.IsNonZero := by
      intro he
      have ez : β Q.grading = 0 := congrFun he Q.grading
      simp [ez] at hβ
    have hw' : (-w).IsNonZero := hw.neg
    let α : Q.RadicalRoot :=
      ⟨⟨-w, by simpa [LieSubalgebra.root] using hw'⟩, by
        change 0 < (-(β Q.grading)).re
        rw [Complex.neg_re]
        exact neg_pos.mpr hβ⟩
    apply Submodule.subset_span
    refine ⟨Submodule.mem_sup_left ⟨x, rfl⟩, [α], by simp, by simp, ?_⟩
    intro H
    have he : Q.radicalWordWeight [α] H = -(β H) := by
      simp only [radicalWordWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [he, neg_neg]
    change ⁅ι (H : 𝔤), ι (x : 𝔤)⁆ = β H • ι (x : 𝔤)
    have hb' : ⁅(H : 𝔤), (x : 𝔤)⁆ = β H • (x : 𝔤) :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    rw [← (ι : 𝔤 →ₗ⁅ℂ⁆ U).map_lie, hb', map_smul]
  rintro y ⟨x, rfl⟩
  exact hf (hS (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ Q.oppositeRadical)))

private theorem oppositeProducts_eq_span_weights (n : ℕ) :
    Q.oppositeProducts n = Submodule.span ℂ (Q.oppositeWeightVectors n) := by
  apply le_antisymm _ (Submodule.span_le.mpr fun _ h ↦ h.1)
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    refine sup_le (Q.oppositeGenerators_le_span_weights n) ?_
    have hR := Q.oppositeGenerators_le_span_weights 0
    calc
      Q.oppositeGenerators * Q.oppositeProducts n ≤
          Submodule.span ℂ (Q.oppositeWeightVectors 1) *
            Submodule.span ℂ (Q.oppositeWeightVectors n) := mul_le_mul' hR ih
      _ = Submodule.span ℂ (Q.oppositeWeightVectors 1 * Q.oppositeWeightVectors n) :=
        Submodule.span_mul_span ℂ _ _
      _ ≤ Submodule.span ℂ (Q.oppositeWeightVectors (n + 1)) := by
        apply Submodule.span_mono
        rintro y ⟨a, ⟨ha, α, ha₀, ha₁, hwa⟩, b, ⟨hb, β, hb₀, hbₙ, hwb⟩, rfl⟩
        have haR : a ∈ Q.oppositeGenerators := by
          simpa only [oppositeProducts, Submodule.mul_bot, sup_bot_eq] using ha
        refine ⟨Submodule.mem_sup_right (Submodule.mul_mem_mul haR hb),
          α ++ β, by simp [ha₀], ?_, ?_⟩
        · rw [List.length_append]
          omega
        · intro H
          have he :
              Q.radicalWordWeight (α ++ β) H = Q.radicalWordWeight α H + Q.radicalWordWeight β H := by
            simp [radicalWordWeight]
          rw [opposite_lie_mul, hwa H, hwb H, smul_mul_assoc, mul_smul_comm, he, neg_add, add_smul]

/-- A bounded opposite nilradical piece has a simultaneous Cartan eigenbasis with
weights given by negatives of nonempty sums of nilradical roots. -/
theorem exists_oppositeProducts_weight_basis (n : ℕ) :
    ∃ (I : Type g) (b : Module.Basis I ℂ (Q.oppositeProducts n))
        (roots : I → List Q.RadicalRoot),
      ∀ i, roots i ≠ [] ∧ (roots i).length ≤ n ∧
        ∀ H : Q.C.h,
          Q.oppositeProductsAction n (LieSubalgebra.inclusion Q.cartan_le_levi H) (b i) =
            -(Q.radicalWordWeight (roots i) H) • b i := by
  classical
  let S := Q.oppositeProducts n
  let W : Set S := {x | (x : U) ∈ Q.oppositeWeightVectors n}
  have hmap : S ≤ (Submodule.span ℂ W).map S.subtype := by
    refine (Q.oppositeProducts_eq_span_weights n).trans_le ?_
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨⟨x, hx.1⟩, Submodule.subset_span hx, rfl⟩
  have hW : ⊤ ≤ Submodule.span ℂ W := by
    intro x _
    obtain ⟨y, hy, he⟩ := hmap x.property
    exact (Subtype.ext he : y = x) ▸ hy
  let I := ↥((linearIndepOn_empty ℂ (id : S → S)).extend (Set.empty_subset W))
  let b : Module.Basis I ℂ S := Module.Basis.ofSpan hW
  have hb (i : I) : (b i : U) ∈ Q.oppositeWeightVectors n :=
    Module.Basis.ofSpan_subset hW (Set.mem_range_self i)
  have hr (i : I) := (hb i).2
  choose roots hne hn hweights using hr
  refine ⟨I, b, roots, fun i ↦ ⟨hne i, hn i, fun H ↦ ?_⟩⟩
  apply Subtype.ext
  exact hweights i H

end ClassicalFPP.ProperThetaStableParabolic
