import ClassicalFPP.SectionFiveExchangeReverseHighest
import ClassicalFPP.SectionFiveExchangeSymmetricFibreHom

/-! The reverse exchange on the original independent-line coefficient. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct DirectSum Matrix BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

private local instance reverseFibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

/- Transport the irreducible cyclic submodule back to the exchange coordinates. -/
private theorem reverseCyclic
    {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
    (A B : ℂ) (z : M) (hz : z ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, z⁆ = (A * a + B * b) • z)
    (hA : ⁅exchangeE 0, z⁆ = 0) (hB : ⁅exchangeE 1, z⁆ = 0) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : Module.Finite ℂ U)
      (_ : LieRingModule exchangeLie U) (_ : LieModule ℂ exchangeLie U)
      (_ : LieModule.IsIrreducible ℂ exchangeLie U)
      (ι : U →ₗ⁅ℂ,exchangeLie⁆ M) (u : U), ι u = z ∧ Function.Injective ι := by
  let r : LieRingModule exchangeLie M := inferInstance
  let m : LieModule ℂ exchangeLie M := inferInstance
  let d := LieModule.toEnd ℂ exchangeLie M
  let f := d.comp exchangePlaneSwapLieEquiv.toLieHom
  have hs := exchangeHighest_ordered_lieSpan_irreducible A B z hz hH hA hB
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
  let S := LieSubmodule.lieSpan ℂ exchangeLie {z}
  let u : S := ⟨z, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  letI : LieModule.IsIrreducible ℂ exchangeLie S := hs
  letI : Nontrivial S := nontrivial_of_ne u 0 (fun h ↦ hz (congrArg Subtype.val h))
  let J := S.incl.toLinearMap
  have hfin : Module.Finite ℂ S := Module.Finite.of_injective J Subtype.val_injective
  let a := (LieModule.toEnd ℂ exchangeLie S).comp exchangePlaneSwapLieEquiv.symm.toLieHom
  have hi := lieIrreducible_pullback_equiv (M := S) exchangePlaneSwapLieEquiv.symm
  have hJ (X : exchangeLie) (y : S) : J (a X y) = d X (J y) := by
    change d (exchangePlaneSwapLieEquiv (exchangePlaneSwapLieEquiv.symm X)) (J y) = _
    rw [LieEquiv.apply_symm_apply]
  letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
  letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
  letI : LieRingModule exchangeLie M := r
  letI : LieModule ℂ exchangeLie M := m
  let ι : S →ₗ⁅ℂ,exchangeLie⁆ M := { J with map_lie' := fun {X y} ↦ hJ X y }
  exact ⟨S, inferInstance, inferInstance, hfin, LieRingModule.compLieHom S a,
    LieModule.compLieHom S a, hi, ι, u, rfl, fun _ _ h ↦ Subtype.ext h⟩

/- The trace on the first plane vanishes on commutators with the two line factors. -/
private theorem reverseTrace_invariant
    (X : ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (Y : exchangeNoncompact (Fin 2)) :
    exchangeFirstPlaneTrace (⁅minusculeIndependentLinesLieHom X, Y⁆).val = 0 := by
  let tr := exchangeFirstPlaneTrace.comp (exchangeNoncompact (Fin 2)).incl.toLinearMap
  change tr ⁅minusculeIndependentLinesLieHom X, Y⁆ = 0
  induction X using DirectSum.induction_on with
  | zero => simp only [map_zero, zero_lie]
  | add X Z hX hZ => simp only [map_add, add_lie, hX, hZ, add_zero]
  | of i X =>
    have hmat (L : exchangeLie) : tr ⁅L, Y⁆ =
        ⁅L.val, Y.val⁆ (.inl 0) (.inl 0) + ⁅L.val, Y.val⁆ (.inr 0) (.inr 0) := rfl
    have hb (k : Fin 3) : tr ⁅minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k), Y⁆ = 0 := by
      have h := exchangeIndependentLines_generator i k
      rw [finiteSl2Generator, minusculeIndependentLinesLieHom_of] at h
      rw [h, hmat]
      fin_cases i <;> fin_cases k <;>
        norm_num [exchangeE, exchangeF, exchangeH, exchangeCartan, exchangePositiveRoot,
          Ring.lie_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.single, Matrix.diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring
    rw [minusculeIndependentLinesLieHom_of, ← (TauCeti.slFinTwoBasis ℂ).sum_repr X]
    simp only [map_sum, map_smul, sum_lie, smul_lie, hb, smul_zero, Finset.sum_const_zero]

/-- From the additional exchange row, the partial trace on the noncompact
tensor detects the irreducible constituent of the original lowest row. -/
theorem exchangeReverseFibre
    {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] [Nontrivial T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    [LieModule.IsIrreducible ℂ exchangeLie T]
    (ν : Weight 2) (hk : ν 0 ≤ 1) (hkl : ν 0 ≤ ν 1)
    (v : T) (hv : v ≠ 0)
    (hvH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ =
      (((ν 1 + 1 : ℕ) : ℂ) * a + ((1 - ν 0 : ℕ) : ℂ) * b) • v)
    (hvA : ⁅exchangeE 0, v⁆ = 0) (hvB : ⁅exchangeE 1, v⁆ = 0) :
    let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let W₂ := ⨂[ℂ] k : Fin 2, Sym[ℂ]^(ν k) (ℂ × ℂ)
    letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    ∀ (Φ : T →ₗ⁅ℂ,G⁆ W₂) (ψ : W₂ →ₗ⁅ℂ,G⁆ T), (∀ w, Φ (ψ w) = w) →
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : Module.Finite ℂ U)
        (_ : LieRingModule exchangeLie U) (_ : LieModule ℂ exchangeLie U)
        (_ : LieModule.IsIrreducible ℂ exchangeLie U)
        (ι : U →ₗ⁅ℂ,exchangeLie⁆ (exchangeNoncompact (Fin 2) ⊗[ℂ] T)) (u : U),
        u ≠ 0 ∧ (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 1 : ℂ) * x + (ν 0 : ℂ) * y) • u) ∧
        ⁅exchangeE 0, u⁆ = 0 ∧ ⁅exchangeE 1, u⁆ = 0 ∧
        (letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
         letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
         ∃ Ψ : U →ₗ⁅ℂ,G⁆ W₂, Ψ u ≠ 0 ∧ ∀ z, Ψ z = exchangeTraceCoefficient Φ.toLinearMap (ι z)) := by
  intro G W₂
  letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  intro Φ ψ hψ
  let c := quaternionicResidualCoefficientHighest ν
  let w := ψ c
  have hp := quaternionicSymmetricTensor_primitive ν
  have hw : w ≠ 0 := fun h ↦ hp.1 ((hψ c).symm.trans ((congrArg Φ h).trans Φ.toLinearMap.map_zero))
  have hCartan (i : Fin 2) :
      ⁅minusculeIndependentLinesLieHom (finiteSl2Generator i 2), w⁆ = (ν i : ℂ) • w := by
    have h : ⁅finiteSl2Generator i 2, c⁆ = (ν i : ℂ) • c := hp.2.1 i
    exact (ψ.map_lie (finiteSl2Generator i 2) c).symm.trans
      ((congrArg ψ h).trans (ψ.toLinearMap.map_smul _ c))
  have hwH (a b : ℂ) : ⁅exchangeH a b, w⁆ = ((ν 1 : ℂ) * a + (ν 0 : ℂ) * b) • w := by
    have h₀ := hCartan 0
    have h₁ := hCartan 1
    rw [show minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 2) =
      exchangeH 0 1 by simpa using exchangeIndependentLines_generator 0 2] at h₀
    rw [show minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 2) =
      exchangeH 1 0 by simpa using exchangeIndependentLines_generator 1 2] at h₁
    rw [exchangeH_linear, add_lie, smul_lie, smul_lie, h₁, h₀]
    module
  have hwB : ⁅exchangeE 1, w⁆ = 0 := by
    have he : minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 0) =
        (2 : ℂ) • exchangeE 1 := by simpa using exchangeIndependentLines_generator 0 0
    have hc : ⁅finiteSl2Generator (0 : Fin 2) 0, c⁆ = 0 := hp.2.2 0
    have h : ⁅minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 0), w⁆ = 0 :=
      (ψ.map_lie (finiteSl2Generator (0 : Fin 2) 0) c).symm.trans
        ((congrArg ψ hc).trans ψ.toLinearMap.map_zero)
    rw [he, smul_lie] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  obtain ⟨z, htr, hH, hA, hB⟩ :=
    exchangeReverseHighest (ν 1) (ν 0) hk hkl v hv hvH hvA hvB w hw hwH hwB
  have hΦz : exchangeTraceCoefficient Φ.toLinearMap z ≠ 0 := by
    have h : exchangeTraceCoefficient Φ.toLinearMap =
        Φ.toLinearMap.comp (exchangeTraceCoefficient (LinearMap.id : T →ₗ[ℂ] T)) := by
      apply TensorProduct.ext'
      intro Y t
      simp only [exchangeTraceCoefficient_tmul, LinearMap.comp_apply, LinearMap.id_apply, map_smul]
    rw [h, LinearMap.comp_apply, htr, map_smul]
    change (2 : ℂ) • Φ (ψ c) ≠ 0
    rw [hψ]
    exact smul_ne_zero (by norm_num) hp.1
  have hz : z ≠ 0 := fun h ↦ hΦz (by rw [h, map_zero])
  letI : Module.Finite ℂ (exchangeNoncompact (Fin 2)) :=
    Module.Finite.of_injective (exchangeNoncompact (Fin 2)).incl.toLinearMap Subtype.val_injective
  obtain ⟨U, hAdd, hMod, hFin, hRing, hLie, hIrr, ι, u, hu, hinj⟩ :=
    reverseCyclic (ν 1) (ν 0) z hz hH hA hB
  refine ⟨U, hAdd, hMod, hFin, hRing, hLie, hIrr, ι, u, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hz (by rw [← hu, h, map_zero])
  · intro x y
    apply hinj
    rw [ι.map_lie, map_smul, hu, hH]
  · apply hinj
    rw [ι.map_lie, hu, hA, map_zero]
  · apply hinj
    rw [ι.map_lie, hu, hB, map_zero]
  letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
  have hTrace (X : G) (t : exchangeNoncompact (Fin 2) ⊗[ℂ] T) :
      exchangeTraceCoefficient Φ.toLinearMap ⁅minusculeIndependentLinesLieHom X, t⁆ =
        ⁅X, exchangeTraceCoefficient Φ.toLinearMap t⁆ := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [lie_zero, map_zero]
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]
    | tmul Y t =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, exchangeTraceCoefficient_tmul,
        exchangeTraceCoefficient_tmul, exchangeTraceCoefficient_tmul, reverseTrace_invariant,
        zero_smul, zero_add, lie_smul]
      exact congrArg (fun y : W₂ ↦ exchangeFirstPlaneTrace Y.val • y) (Φ.map_lie X t)
  let J := (exchangeTraceCoefficient Φ.toLinearMap).comp ι.toLinearMap
  let Ψ : U →ₗ⁅ℂ,G⁆ W₂ :=
    { J with
      map_lie' := by
        intro X y
        change exchangeTraceCoefficient Φ.toLinearMap (ι ⁅minusculeIndependentLinesLieHom X, y⁆) =
          ⁅X, exchangeTraceCoefficient Φ.toLinearMap (ι y)⁆
        rw [ι.map_lie]
        exact hTrace X (ι y) }
  refine ⟨Ψ, ?_, fun _ ↦ rfl⟩
  change exchangeTraceCoefficient Φ.toLinearMap (ι u) ≠ 0
  rwa [hu]

end ClassicalFPP.SectionFive
