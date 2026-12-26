import ClassicalFPP.RationalFirstLevel
import ClassicalFPP.CompactLieReductive
import ClassicalFPP.ReductiveHighestWeightOrbit

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}
  (D : CompactWeightData P)

local notation "K" => P.k
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "inclD" => PositiveCartan.derivedCartanIncl D.h
local notation "R₀" => IsKilling.rootSystem (b)

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical

local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h

local instance : IsKilling ℂ S := isKilling_derivedSeries

/-- The originally normalized compact coroot is the image of the associated
coroot in the derived compact Cartan. -/
theorem coroot_eq_derivedCoroot (α : D.h.root) (β : (b).root)
    (hβ : ∀ H : b, β.1 H = α.1 (inclD H)) :
    D.coroot α = inclD (IsKilling.coroot β.1) := by
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  let a : Module.Dual ℂ D.h := α.1
  have ha : (a : D.h → ℂ) ≠ 0 := D.h.isNonZero_coe_root α
  have hx : x.val ∈ S := rootSpace_le_derivedSeries D.h (a : D.h → ℂ) ha x.property
  have hy : y.val ∈ S := rootSpace_le_derivedSeries D.h
    ((-a : Module.Dual ℂ D.h) : D.h → ℂ) (by
      intro hz
      apply ha
      funext H
      have he := congrFun hz H
      exact neg_eq_zero.mp he) y.property
  let X : S := ⟨x.val, hx⟩
  let Y : S := ⟨y.val, hy⟩
  have hd : ((D.coroot α : D.h) : K) ∈ S := hxy ▸ (S).lie_mem hy
  let T : b := ⟨⟨D.coroot α, hd⟩, (D.coroot α).property⟩
  have hX : X ∈ rootSpace (b) (β.1 : b → ℂ) := by
    have hmem := mem_rootSpace_comap_ideal_of_mem D.h (S)
      center_sup_derived_toSubmodule (a : D.h → ℂ) X x.property
    have he : (β.1 : b → ℂ) = fun H ↦ a ⟨H.1.1, H.2⟩ := funext fun H ↦ hβ H
    rw [he]
    exact hmem
  have hY : Y ∈ rootSpace (b) (-β.1 : b → ℂ) := by
    have hmem := mem_rootSpace_comap_ideal_of_mem D.h (S)
      center_sup_derived_toSubmodule (fun H : D.h ↦ -α.1 H) Y y.property
    have he : (-(β.1 : b → ℂ)) = fun H ↦ -α.1 ⟨H.1.1, H.2⟩ :=
      funext fun H ↦ congrArg Neg.neg (hβ H)
    rw [he]
    exact hmem
  have hT : T ∈ corootSpace β.1 := by
    apply (mem_corootSpace β.1).mpr
    apply Submodule.subset_span
    exact ⟨X, hX, Y, hY, Subtype.ext hxy⟩
  have ht : β.1 T = 2 := (hβ T).trans (D.coroot_normalized α)
  exact congrArg (inclD) (IsKilling.eq_coroot_of_mem_corootSpace_of_two β.1 hT ht)

private theorem exists_lift_with_invariant
    {I M N V C : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (R : RootPairing I ℂ M N) (f : V → M) (c : V → C)
    (hstep : ∀ (i : I) (v : V), ∃ v', f v' = RootPairing.Equiv.reflection R i • f v ∧ c v' = c v)
    (w : R.weylGroup) (v : V) : ∃ v', f v' = w • f v ∧ c v' = c v := by
  obtain ⟨w, hw⟩ := w
  change ∃ v', f v' = w • f v ∧ c v' = c v
  revert v
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact hstep i
  | one =>
    intro v
    exact ⟨v, (one_smul _ _).symm, rfl⟩
  | mul x y _ _ hx hy =>
    intro v
    obtain ⟨v₁, hv₁, hc₁⟩ := hy v
    obtain ⟨v₂, hv₂, hc₂⟩ := hx v₁
    refine ⟨v₂, ?_, hc₂.trans hc₁⟩
    rw [hv₂, hv₁, mul_smul]

set_option maxHeartbeats 3500000 in
/-- A Weyl translate on the derived Cartan admits a lift to the original
compact Cartan with the same central restriction and the same squared norm. -/
theorem exists_weight_of_derivedWeyl (μ : Module.Dual ℂ D.h)
    (w : (R₀).weylGroup) :
    ∃ ν : Module.Dual ℂ D.h,
      ν.comp (inclD) = w.val.weightEquiv (R₀) (R₀) (μ.comp (inclD)) ∧
      (∀ x : D.h, (x : K) ∈ center ℂ K → ν x = μ x) ∧
      D.weightForm ν ν = D.weightForm μ μ := by
  let f (ν : Module.Dual ℂ D.h) : Module.Dual ℂ b := ν.comp (inclD)
  let c (ν : Module.Dual ℂ D.h) :=
    ((fun x : {x : D.h // (x : K) ∈ center ℂ K} ↦ ν x.val), D.weightForm ν ν)
  obtain ⟨e, he⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical D.h
  have hstep (β : (b).root) (v : Module.Dual ℂ D.h) :
      ∃ v', f v' = RootPairing.Equiv.reflection (R₀) β • f v ∧ c v' = c v := by
    obtain ⟨α, hα⟩ := e.surjective β
    have hβ (t : b) : β.1 t = α.1 ((inclD) t) := hα ▸ he α t
    have hc := D.coroot_eq_derivedCoroot α β hβ
    have hαres : (α.1 : Module.Dual ℂ D.h).comp (inclD) = (R₀).root β :=
      LinearMap.ext fun x ↦ (hβ x).symm
    let v' := v - v (D.coroot α) • (α.1 : Module.Dual ℂ D.h)
    have hnorm : D.weightForm v' v' = D.weightForm v v := D.reflection_invariant α v v
    have hcentre (x : {x : D.h // (x : K) ∈ center ℂ K}) : v' x.val = v x.val := by
      change v x.val - v (D.coroot α) • α.1 x.val = v x.val
      rw [root_apply_center_eq_zero D.h α x.val x.property, smul_zero, sub_zero]
    have hI : c v' = c v := Prod.ext (funext hcentre) hnorm
    refine ⟨v', ?_, hI⟩
    change (v - v (D.coroot α) • (α.1 : Module.Dual ℂ D.h)).comp (inclD) =
      RootPairing.Equiv.reflection (R₀) β • (v.comp (inclD))
    rw [RootPairing.Equiv.reflection_smul, (R₀).reflection_apply]
    have hc' : v (D.coroot α) = (R₀).coroot' β (v.comp (inclD)) := by
      change v (D.coroot α) = v ((inclD) (IsKilling.coroot β.1))
      exact congrArg (fun x : D.h ↦ v x) hc
    calc
      _ = v.comp (inclD) - v (D.coroot α) •
          (α.1 : Module.Dual ℂ D.h).comp (inclD) := by
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
      _ = _ := congrArg₂ (fun c : ℂ => fun a : Module.Dual ℂ b =>
        v.comp (inclD) - c • a) hc' hαres
  obtain ⟨ν, hν, hI⟩ := exists_lift_with_invariant (R₀) f c hstep w μ
  exact ⟨ν, hν, fun x hx ↦ congrFun (congrArg Prod.fst hI) ⟨x, hx⟩, congrArg Prod.snd hI⟩

/-- The original squared compact norm is determined by the derived Weyl
orbit and the restriction to the centre. -/
theorem weightNorm_eq_of_derivedWeyl (μ ν : Module.Dual ℂ D.h)
    (w : (R₀).weylGroup)
    (hw : ν.comp (inclD) = w.val.weightEquiv (R₀) (R₀) (μ.comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = μ x) :
    D.weightForm ν ν = D.weightForm μ μ := by
  obtain ⟨ξ, hξ, hξz, hξn⟩ := D.exists_weight_of_derivedWeyl μ w
  have he : ν = ξ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz', y, hy, he⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
      center_sup_derived_toSubmodule x
    let z₀ : D.h := ⟨z, center_le_of_isCartanSubalgebra D.h hz'⟩
    let y₀ : b := ⟨y, hy⟩
    have hsum : x = z₀ + (inclD) y₀ := Subtype.ext he
    have hy₀ : ν ((inclD) y₀) = ξ ((inclD) y₀) := LinearMap.congr_fun (hw.trans hξ.symm) y₀
    rw [hsum, map_add, map_add, hy₀, hz z₀ hz', hξz z₀ hz']
  rw [he]
  exact hξn

end ClassicalFPP.CompactWeightData

