import ClassicalFPP.SectionSixFilledAxes

/-! Ordered bases of the full orthogonal exterior powers. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- A prescribed increasing listing of an exterior basis index gives
its basis vector even if the lengths are written in different orders. -/
private theorem ordered_basis {ι : Type} [Fintype ι] [LinearOrder ι]
    {m n : ℕ} (S : Set.powersetCard ι m) (e : Fin n → ι)
    (h : m = n) (he : StrictMono e) (hm : ∀ i, e i ∈ S.val) :
    (axisExteriorBasis m S : ExteriorAlgebra ℂ (ι → ℂ)) =
      ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ _ ∘ e) := by
  subst n
  rw [Finset.orderEmbOfFin_unique S.prop hm he]
  unfold axisExteriorBasis
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe]
  rfl

namespace IntegralDatum
variable (R : IntegralDatum)

def axisNumber : R.Axis → ℕ
  | .inl (.inl i) => R.f + i.val
  | .inl (.inr i) => R.f + R.r + i.val
  | .inr i => i.val

theorem axisNumber_injective : Function.Injective R.axisNumber := by
  rintro ((i | i) | i) ((j | j) | j) h <;> simp [axisNumber] at h ⊢ <;> omega

/-- Put the real axes before the two ordered families of isotropic axes. -/
@[instance_reducible] def axisOrder : LinearOrder R.Axis := LinearOrder.lift' R.axisNumber R.axisNumber_injective

attribute [local instance] IntegralDatum.axisOrder

theorem realAxis_increasing : @StrictMono _ _ _ R.axisOrder.toPreorder R.realAxis := by
  intro i j h
  exact (show i.val < j.val from h)

theorem plusAxis_increasing : @StrictMono _ _ _ R.axisOrder.toPreorder R.plusAxis := by
  intro i j h
  exact (show R.f + i.val < R.f + j.val from Nat.add_lt_add_left h _)

theorem real_lt_plus (i : Fin R.f) (j : Fin R.r) :
    @LT.lt R.Axis R.axisOrder.toLT (R.realAxis i) (R.plusAxis j) :=
  show i.val < R.f + j.val from lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)

theorem rowsAt_zero : R.rowsAt 0 = Finset.univ := by
  ext i
  simp [rowsAt]
  have := R.degrees i
  omega

theorem columnHeight_zero : R.columnHeight 0 = R.r + R.odd.card := by
  simp [columnHeight, rowsAt_zero]

/-- Indices of the first column after separating the plane vectors. -/
def firstIndex {n : ℕ} (S : Set.powersetCard (Fin R.f) n) :
    Set.powersetCard R.Axis (R.r + n) :=
  ⟨R.planeAxes 0 ∪ S.val.map R.realAxis, by
    have hd : Disjoint (R.planeAxes 0) (S.val.map R.realAxis) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, _, he⟩ := Finset.mem_map.mp hy
      exact Sum.inr_ne_inl he
    change (_ ∪ _ : Finset _).card = R.r + n
    rw [Finset.card_union_of_disjoint hd, Finset.card_map,
      show S.val.card = n from S.prop, planeAxes, Finset.card_map,
      rowsAt_zero, Finset.card_univ, Fintype.card_fin]⟩

private theorem append_increasing {ι : Type} [LinearOrder ι]
    {m n : ℕ} (a : Fin m → ι) (b : Fin n → ι) (ha : StrictMono a) (hb : StrictMono b)
    (h : ∀ i j, a i < b j) : StrictMono (Fin.append a b) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact ha hij
  · exact h _ _
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
    omega
  · exact hb ((Fin.natAdd_lt_natAdd_iff _).mp hij)

/-- There is no undetermined sign in the saturated basis tensor. -/
theorem firstIndex_basis {n : ℕ} (S : Set.powersetCard (Fin R.f) n) :
    axisExteriorBasis (R.r + n) (R.firstIndex S) =
      R.fill n (axisExteriorBasis n S) := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  let T : Set.powersetCard (Fin R.r) R.r := ⟨Finset.univ, Finset.card_fin _⟩
  let p := Set.powersetCard.ofFinEmbEquiv.symm T
  let a := R.realAxis ∘ e
  let b := R.plusAxis ∘ p
  have hm (i) : Fin.append a b i ∈ (R.firstIndex S).val := by
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e i,
        Finset.orderEmbOfFin_mem S.val S.prop i, rfl⟩)
    | right i =>
      rw [Fin.append_right]
      apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      exact ⟨p i, R.rowsAt_zero.symm ▸ Finset.mem_univ _, rfl⟩
  have he := append_increasing a b (fun _ _ h ↦ R.realAxis_increasing (e.strictMono h))
    (fun _ _ h ↦ R.plusAxis_increasing (p.strictMono h)) (fun i j ↦ R.real_lt_plus _ _)
  apply Subtype.ext
  rw [ordered_basis _ _ (Nat.add_comm R.r n) he hm]
  unfold fill planes axisExteriorBasis
  rw [fillColumn_coe, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, Fin.append_left, Fin.append_left]
    exact (R.includeLines_basis (e i)).symm
  | right i => rw [Function.comp_apply, Fin.append_right, Fin.append_right]; rfl

end IntegralDatum
end ClassicalFPP.SectionSix
