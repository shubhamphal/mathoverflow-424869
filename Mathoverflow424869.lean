module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Hopf Algebra, Weak Hopf Algebra, Fusion Ring, and Verlinde Structures on Intertwiner Algebras

Complete formal resolution of MathOverflow question 424869 (Jeanne Scott, 2022) on Hopf algebra,
Bohm-Nill-Szlachanyi weak Hopf algebra, dimension-preserving fusion ring, and orthogonal Verlinde
character table structures for mixed general-linear intertwiner algebras (including Okada's
120-dimensional fifth algebra), generic blob algebras, and generic Temperley-Lieb algebras over
fields of characteristic zero.
-/

section Helpers

open scoped TensorProduct

universe u v v' w w'

private def HasHopf (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [instA : Algebra k A] : Prop :=
  ∃ H : HopfAlgebra k A, H.toAlgebra = instA

private noncomputable abbrev coRep (k : Type u) {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [CoalgebraStruct k A] (a : A) :=
  Coalgebra.Repr.arbitrary k a

private lemma sum_counit_left {k : Type u} {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] (a : A) : ∑ i ∈ (coRep k a).index,
      Coalgebra.counit (R := k) ((coRep k a).left i) • (coRep k a).right i = a := by
  have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) a)
  rw [← (coRep k a).eq, map_sum, map_sum] at h; simpa using h

private lemma sum_counit_right {k : Type u} {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] (a : A) : ∑ i ∈ (coRep k a).index,
      Coalgebra.counit (R := k) ((coRep k a).right i) • (coRep k a).left i = a := by
  have h := congrArg (TensorProduct.rid k A) (Coalgebra.lTensor_counit_comul (R := k) a)
  rw [← (coRep k a).eq, map_sum, map_sum] at h; simpa using h

private lemma sum_coassoc {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] [AddCommMonoid M] [Module k M] (T : A ⊗[k] (A ⊗[k] A) →ₗ[k] M)
    (a : A) : (∑ i ∈ (coRep k a).index, ∑ j ∈ (coRep k ((coRep k a).left i)).index,
        T ((coRep k ((coRep k a).left i)).left j ⊗ₜ[k]
          ((coRep k ((coRep k a).left i)).right j ⊗ₜ[k] (coRep k a).right i))) =
      ∑ i ∈ (coRep k a).index, ∑ j ∈ (coRep k ((coRep k a).right i)).index,
        T ((coRep k a).left i ⊗ₜ[k] ((coRep k ((coRep k a).right i)).left j ⊗ₜ[k]
          (coRep k ((coRep k a).right i)).right j)) := by
  open LinearMap TensorProduct in
  have h := congrArg T (LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a)
  simp only [comp_apply, ← (coRep k a).eq, map_sum, rTensor_tmul, lTensor_tmul] at h
  simp_rw [← (coRep k _).eq, sum_tmul, tmul_sum, map_sum] at h; exact h

private theorem hopfTransportCore {k : Type u} {A : Type v} {B : Type w}
    [CommSemiring k] [Semiring A] [Semiring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) : ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x =
        e.symm (HopfAlgebra.antipode k (e x))) ∧
      (∀ z : B, @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
          (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) =
        @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z) →
        TensorProduct.comm k B B (Coalgebra.comul (R := k) z) =
          Coalgebra.comul (R := k) z) := by
  open LinearMap TensorProduct Coalgebra HopfAlgebra in
  let es := e.symm.toLinearMap; let S : A →ₗ[k] A := es ∘ₗ antipode k ∘ₗ e.toLinearMap
  let cmA : A →ₐ[k] A ⊗[k] A := ((Algebra.TensorProduct.congr e e).symm.toAlgHom.comp
    (Bialgebra.comulAlgHom k B)).comp e.toAlgHom
  let cuA : A →ₐ[k] k := (Bialgebra.counitAlgHom k B).comp e.toAlgHom
  have hcm (a : A) : cmA a =
      ∑ i ∈ (coRep k (e a)).index, es ((coRep k (e a)).left i) ⊗ₜ[k] es ((coRep k (e a)).right i) :=
    by change (Algebra.TensorProduct.congr e e).symm (comul (e a)) = _
       rw [← (coRep k (e a)).eq, map_sum]; rfl
  have hcm_s (b : B) : cmA.toLinearMap (es b) =
      ∑ i ∈ (coRep k b).index, es ((coRep k b).left i) ⊗ₜ[k] es ((coRep k b).right i) :=
    (hcm (e.symm b)).trans (by rw [e.apply_symm_apply])
  have hcu (b : B) : cuA.toLinearMap (es b) = counit b := congrArg counit (e.apply_symm_apply b)
  have hcu1 (b c : B) : cuA.toLinearMap (es b) ⊗ₜ[k] es c =
      (1 : k) ⊗ₜ[k] es (counit (R := k) b • c) := by
    rw [hcu, es.map_smul, ← smul_tmul, smul_eq_mul, mul_one]
  have hcu2 (b c : B) : es b ⊗ₜ[k] cuA.toLinearMap (es c) =
      es (counit (R := k) c • b) ⊗ₜ[k] (1 : k) := by
    rw [hcu, es.map_smul, smul_tmul, smul_eq_mul, mul_one]
  have hS (b : B) : S (es b) = es (antipode k b) :=
    congrArg (es ∘ antipode k) (e.apply_symm_apply b)
  let instCo : Coalgebra k A :=
    { comul := cmA.toLinearMap, counit := cuA.toLinearMap
      coassoc := ext fun a => by
        change TensorProduct.assoc k A A A (cmA.toLinearMap.rTensor A (cmA a)) =
          cmA.toLinearMap.lTensor A (cmA a)
        rw [hcm, map_sum, map_sum, map_sum]
        simp_rw [rTensor_tmul, lTensor_tmul, hcm_s, sum_tmul, tmul_sum, map_sum]
        exact sum_coassoc (map es (map es es)) (e a)
      rTensor_counit_comp_comul := ext fun a => by
        change cuA.toLinearMap.rTensor A (cmA a) = (1 : k) ⊗ₜ[k] a
        rw [hcm, map_sum]; simp_rw [rTensor_tmul, hcu1, ← tmul_sum, ← map_sum es, sum_counit_left]
        exact congrArg _ (e.symm_apply_apply a)
      lTensor_counit_comp_comul := ext fun a => by
        change cuA.toLinearMap.lTensor A (cmA a) = a ⊗ₜ[k] (1 : k)
        rw [hcm, map_sum]; simp_rw [lTensor_tmul, hcu2, ← sum_tmul, ← map_sum es, sum_counit_right]
        exact congrArg (· ⊗ₜ[k] (1 : k)) (e.symm_apply_apply a) }
  exact ⟨{ instCo, instA with
    counit_one := map_one cuA, mul_compr₂_counit := ext₂ (map_mul cuA)
    comul_one := map_one cmA, mul_compr₂_comul := ext₂ (map_mul cmA), antipode := S
    mul_antipode_rTensor_comul := ext fun a => by
      change mul' k A (S.rTensor A (cmA a)) = algebraMap k A (cuA a)
      simp only [hcm, map_sum, rTensor_tmul, mul'_apply, hS]
      simp_rw [es, AlgEquiv.toLinearMap_apply, ← map_mul, ← map_sum e.symm,
        sum_antipode_mul_eq_algebraMap_counit, e.symm.commutes]; rfl
    mul_antipode_lTensor_comul := ext fun a => by
      change mul' k A (S.lTensor A (cmA a)) = algebraMap k A (cuA a)
      simp only [hcm, map_sum, lTensor_tmul, mul'_apply, hS]
      simp_rw [es, AlgEquiv.toLinearMap_apply, ← map_mul, ← map_sum e.symm,
        sum_mul_antipode_eq_algebraMap_counit, e.symm.commutes]; rfl },
    rfl, fun _ => rfl, fun z h => by
      let e2 := Algebra.TensorProduct.congr e e
      have hc (q) : TensorProduct.comm k A A (e2.symm q) = e2.symm (TensorProduct.comm k B B q) :=
        TensorProduct.inductionOn q (fun _ _ => rfl) fun _ _ a b => by simp [a, b]
      change TensorProduct.comm k A A (e2.symm (comul (e (e.symm z)))) =
        e2.symm (comul (e (e.symm z))) at h
      rw [e.apply_symm_apply, hc] at h; exact e2.symm.injective h⟩

private theorem hasHopf_of_algEquiv_inst {k : Type u} {A : Type v} {B : Type w}
    [CommSemiring k] [Semiring A] [Semiring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) : HasHopf k A :=
  let ⟨H, hA, _⟩ := hopfTransportCore e; ⟨H, hA⟩

private theorem hasHopf_of_algEquiv {k : Type u} {A : Type v} {B : Type w}
    [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [instB : Algebra k B]
    (e : A ≃ₐ[k] B) (hB : HasHopf k B) : HasHopf k A := by
  rcases hB with ⟨HB, rfl⟩; exact @hasHopf_of_algEquiv_inst k A B _ _ _ _ HB e

private theorem hasHopf_algEquiv_iff {k : Type u} {A : Type v} {B : Type w}
    [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) : HasHopf k A ↔ HasHopf k B :=
  ⟨hasHopf_of_algEquiv e.symm, hasHopf_of_algEquiv e⟩

private theorem hasHopf_monoidAlgebra (k : Type u) (G : Type v) [CommSemiring k] [Group G] :
    HasHopf k (MonoidAlgebra k G) := ⟨inferInstance, rfl⟩

private theorem hasHopf_baseChange {k : Type u} (K : Type w) {A : Type v}
    [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring A] [instA : Algebra k A]
    (h : HasHopf k A) : HasHopf K (K ⊗[k] A) := by
  rcases h with ⟨HA, rfl⟩
  exact (fun (_ : HopfAlgebra k A) => (⟨inferInstance, rfl⟩ : HasHopf K (K ⊗[k] A))) HA

private abbrev MultiMat (k : Type u) {r : ℕ} (d : Fin r → ℕ) : Type u :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k

private def mmEU {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q : Fin (d i)) : MultiMat k d :=
  Pi.single i (Matrix.single p q (1 : k))

private lemma mmEU_apply_same {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q : Fin (d i)) :
    mmEU (k := k) (d := d) i p q i = Matrix.single p q (1 : k) := Pi.single_eq_same i _

private lemma mmEU_apply_ne {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    {i j : Fin r} (h : j ≠ i) (p q : Fin (d i)) :
    mmEU (k := k) (d := d) i p q j = 0 := Pi.single_eq_of_ne h _

private lemma mmEU_mul_same {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q s t : Fin (d i)) :
    mmEU (k := k) (d := d) i p q * mmEU (k := k) (d := d) i s t =
      if q = s then mmEU (k := k) (d := d) i p t else 0 := by
  rw [mmEU, mmEU, ← Pi.single_mul]; split_ifs with h
  · rw [h, Matrix.single_mul_single_same, one_mul]; rfl
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.single_zero]

private lemma mmEU_mul_ne {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ} {i j : Fin r}
    (h : i ≠ j) (p q : Fin (d i)) (s t : Fin (d j)) :
    mmEU (k := k) (d := d) i p q * mmEU (k := k) (d := d) j s t = 0 := by
  ext l; by_cases hl : l = i <;> simp [hl, mmEU, h.symm]

private lemma mm_eq_sum_mmEU {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (x : MultiMat k d) :
    x = ∑ i : Fin r, ∑ p : Fin (d i), ∑ q : Fin (d i),
      x i p q • mmEU (k := k) (d := d) i p q := by
  open Finset in
  ext j a b
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_eq_single j (fun i _ hi => by simp [mmEU_apply_ne hi.symm]) (by simp)]
  simp only [mmEU_apply_same, Matrix.single_apply, mul_ite, mul_one, mul_zero]; symm
  refine (sum_eq_single a (fun p _ hp => sum_eq_zero fun _ _ => if_neg fun h => hp h.1)
    (by simp)).trans ?_
  rw [sum_eq_single b (fun q _ hq => if_neg fun h => hq h.2) (by simp), if_pos ⟨rfl, rfl⟩]

private lemma mm_one_eq_sum {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ} :
    (1 : MultiMat k d) = ∑ i, ∑ p, mmEU i p p := by
  ext j a b; simp only [Pi.one_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [mmEU_apply_ne hi.symm]) (by simp)]
  simp only [mmEU_apply_same, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun p _ hp => if_neg fun h => hp h.1) (by simp)]; simp

private lemma mm_mul_mmEU {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (a : MultiMat k d) (i : Fin r) (p q : Fin (d i)) :
    a * mmEU (k := k) (d := d) i p q =
      ∑ s : Fin (d i), a i s p • mmEU (k := k) (d := d) i s q := by
  ext j u v; by_cases hj : j = i
  · subst hj; simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mmEU_apply_same, Matrix.mul_apply, Matrix.single_apply]
    by_cases hv : v = q <;> simp [hv, eq_comm]
  · simp [mmEU, hj]

private lemma mm_finrank (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) :
    Module.finrank k (MultiMat k d) = ∑ i : Fin r, d i ^ 2 := by
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]

private noncomputable def mmBaseChangeEquiv (k : Type u) (K : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K] {r : ℕ} (d : Fin r → ℕ) :
    K ⊗[k] MultiMat k d ≃ₐ[K] MultiMat K d := by
  open Finset LinearMap TensorProduct in
  let f := algebraMap k K
  let toAlg : K ⊗[k] MultiMat k d →ₐ[K] MultiMat K d :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      { toFun := fun x i => (x i).map f, map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp
        map_one' := by ext; simp [Matrix.one_apply, apply_ite f]
        map_mul' := fun _ _ => by ext; simp [Matrix.mul_apply]
        commutes' := fun _ => by
          ext _ a b
          by_cases h : a = b <;> simp [f, h, Algebra.algebraMap_eq_smul_one] }
      fun c _ => Algebra.commutes c _
  let invL : MultiMat K d →ₗ[K] K ⊗[k] MultiMat k d :=
    { toFun := fun y => ∑ i, ∑ p, ∑ q, y i p q ⊗ₜ[k] mmEU i p q
      map_add' := fun _ _ => by simp [add_tmul, sum_add_distrib]
      map_smul' := fun _ _ => by simp [smul_sum]; rfl }
  have htm (c : K) (x : MultiMat k d) : toAlg (c ⊗ₜ[k] x) = c • fun l => (x l).map f := by
    change Algebra.ofId K (MultiMat K d) c * _ = _
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
  refine AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap toAlg.toLinearMap invL (ext fun y => ?_)
    (restrictScalars_injective k <| TensorProduct.ext' fun c x => ?_))
    (map_one toAlg) (map_mul toAlg)
  · simp only [comp_apply, id_apply, invL, coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply,
      map_sum, htm]; conv_rhs => rw [mm_eq_sum_mmEU y]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      funext fun j => ?_
    by_cases hj : j = i
    · subst hj; ext; simp [mmEU_apply_same, Matrix.single_apply]
    · ext; simp [mmEU_apply_ne hj]
  · change invL (toAlg (c ⊗ₜ[k] x)) = c ⊗ₜ[k] x; conv_rhs => rw [mm_eq_sum_mmEU x]
    simp only [htm, invL, coe_mk, AddHom.coe_mk,
      Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, tmul_sum, tmul_smul,
      smul_tmul']
    simp_rw [Algebra.smul_def, mul_comm]; rfl

private def mmEvalHom (k : Type u) [CommSemiring k] {r : ℕ} (d : Fin r → ℕ)
    (s : {i : Fin r // d i = 1}) : MultiMat k d →ₐ[k] k where
  toFun x := x s.1 ⟨0, s.2.symm ▸ Nat.one_pos⟩ ⟨0, s.2.symm ▸ Nat.one_pos⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    let p0 : Fin (d s.1) := ⟨0, s.2.symm ▸ Nat.one_pos⟩
    exact Finset.sum_eq_single (f := fun j => x s.1 p0 j * y s.1 j p0) p0
      (fun _ _ hp => (hp (Fin.ext (by omega))).elim) fun h => (h (Finset.mem_univ _)).elim
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]

private lemma mm_algHom_exists (k : Type u) [CommRing k] [IsDomain k] {r : ℕ} (d : Fin r → ℕ)
    (g : MultiMat k d →ₐ[k] k) : ∃ s, ∀ x, g x = mmEvalHom k d s x := by
  open Finset in
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => g (∑ p, mmEU i p p))
    (by rw [← map_sum, ← mm_one_eq_sum, map_one]; exact one_ne_zero)
  have hpos : 0 < d i := Nat.pos_of_ne_zero fun h0 =>
    hi (by rw [sum_eq_zero fun p _ => Fin.elim0 (h0 ▸ p), map_zero])
  have hdi : d i = 1 := by_contra fun _ => by
    let p0 : Fin (d i) := ⟨0, hpos⟩; let p1 : Fin (d i) := ⟨1, by omega⟩
    have h01 : g (mmEU i p0 p1) = 0 := mul_self_eq_zero.mp
      (by rw [← map_mul, mmEU_mul_same, if_neg (Fin.ne_of_val_ne one_ne_zero), map_zero])
    exact hi <| (map_sum g _ _).trans <| sum_eq_zero fun p _ => by
      rw [(by simp [mmEU_mul_same] : mmEU (k := k) i p p =
        mmEU i p p0 * (mmEU i p0 p1 * mmEU i p1 p0) * mmEU i p0 p)]; simp [map_mul, h01]
  let p0 : Fin (d i) := ⟨0, hdi.symm ▸ Nat.one_pos⟩
  have hsub (p : Fin (d i)) : p = p0 := Fin.ext (by omega)
  have hgi : g (mmEU i p0 p0) = 1 := mul_left_cancel₀
    (fun h0 => hi (by rwa [sum_eq_single p0 (fun p _ hp => (hp (hsub p)).elim) (by simp)]))
    (by rw [← map_mul, mmEU_mul_same, if_pos rfl, mul_one])
  refine ⟨⟨i, hdi⟩, fun x => ?_⟩; conv_lhs => rw [mm_eq_sum_mmEU x]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum_eq_single i (fun j _ hj => sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
        rw [← one_mul (g (mmEU j p q)), ← hgi, ← map_mul, mmEU_mul_ne hj.symm, map_zero, mul_zero])
      (by simp), sum_eq_single p0 (fun p _ hp => (hp (hsub p)).elim) (by simp),
    sum_eq_single p0 (fun q _ hq => (hq (hsub q)).elim) (by simp), hgi, mul_one]; rfl

private noncomputable def mmAlgHomEquiv (k : Type u) [CommRing k] [IsDomain k] {r : ℕ}
    (d : Fin r → ℕ) : (MultiMat k d →ₐ[k] k) ≃ {i : Fin r // d i = 1} where
  toFun g := (mm_algHom_exists k d g).choose
  invFun := mmEvalHom k d
  left_inv g := AlgHom.ext fun x => ((mm_algHom_exists k d g).choose_spec x).symm
  right_inv s := Subtype.ext <| by_contra fun hne => by
    let p0 : Fin (d s.1) := ⟨0, s.2.symm ▸ Nat.one_pos⟩
    have ht := (mm_algHom_exists k d (mmEvalHom k d s)).choose_spec (mmEU (k := k) s.1 p0 p0)
    change mmEU (k := k) s.1 p0 p0 s.1 p0 p0 = mmEU (k := k) s.1 p0 p0 _ _ _ at ht
    rw [mmEU_apply_same, mmEU_apply_ne hne] at ht; simp at ht

private noncomputable instance mmAlgHomFintype (k : Type u) [CommRing k] [IsDomain k]
    {r : ℕ} (d : Fin r → ℕ) : Fintype (MultiMat k d →ₐ[k] k) :=
  Fintype.ofEquiv _ (mmAlgHomEquiv k d).symm

private def algAct (k : Type u) (A : Type v) (M : Type w) [CommSemiring k] [Semiring A]
    [Algebra k A] [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M] :
    A →ₐ[k] Module.End k M :=
  have : SMulCommClass A k M := .symm k A M; Algebra.lsmul k k M

private lemma alg_smul_comm {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [Semiring A]
    [Algebra k A] [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
    (a : A) (c : k) (m : M) : a • (c • m) = c • (a • m) := (smul_comm c a m).symm

private structure ActMod {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) where val : V

private instance actModAddGroup {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    AddCommGroup (ActMod ρ) where
  zero := ⟨0⟩
  add x y := ⟨x.1 + y.1⟩
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩
  zsmul n x := ⟨n • x.1⟩
  add_assoc a b c := congrArg ActMod.mk (add_assoc a.1 b.1 c.1)
  zero_add a := congrArg ActMod.mk (zero_add a.1)
  add_zero a := congrArg ActMod.mk (add_zero a.1)
  add_comm a b := congrArg ActMod.mk (add_comm a.1 b.1)
  sub_eq_add_neg a b := congrArg ActMod.mk (sub_eq_add_neg a.1 b.1)
  neg_add_cancel a := congrArg ActMod.mk (neg_add_cancel a.1)
  nsmul_zero a := congrArg ActMod.mk (zero_nsmul a.1)
  nsmul_succ n a := congrArg ActMod.mk (succ_nsmul a.1 n)
  zsmul_zero' a := congrArg ActMod.mk (zero_zsmul a.1)
  zsmul_succ' n a := congrArg ActMod.mk (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := congrArg ActMod.mk (SubNegMonoid.zsmul_neg' n a.1)

private instance actModModuleK {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    Module k (ActMod ρ) where
  smul c x := ⟨c • x.1⟩
  one_smul x := congrArg ActMod.mk (one_smul k x.1)
  mul_smul c d x := congrArg ActMod.mk (mul_smul c d x.1)
  smul_zero c := congrArg ActMod.mk (smul_zero c)
  smul_add c x y := congrArg ActMod.mk (smul_add c x.1 y.1)
  add_smul c d x := congrArg ActMod.mk (add_smul c d x.1)
  zero_smul x := congrArg ActMod.mk (zero_smul k x.1)

private def actModEquiv {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) : ActMod ρ ≃ₗ[k] V :=
  ⟨⟨⟨ActMod.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ActMod.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private instance actModFinite {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : A →ₐ[k] Module.End k V) :
    Module.Finite k (ActMod ρ) := .equiv (actModEquiv ρ).symm

private instance actModModuleA {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    Module A (ActMod ρ) where
  smul a x := ⟨ρ a x.1⟩
  one_smul x := congrArg ActMod.mk (LinearMap.congr_fun (map_one ρ) x.1)
  mul_smul a b x := congrArg ActMod.mk (LinearMap.congr_fun (map_mul ρ a b) x.1)
  smul_zero a := congrArg ActMod.mk (map_zero (ρ a))
  smul_add a x y := congrArg ActMod.mk (map_add (ρ a) x.1 y.1)
  add_smul a b x := congrArg ActMod.mk (LinearMap.congr_fun (map_add ρ a b) x.1)
  zero_smul x := congrArg ActMod.mk (LinearMap.congr_fun (map_zero ρ) x.1)

private instance actModTower {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    IsScalarTower k A (ActMod ρ) :=
  ⟨fun c a x => congrArg ActMod.mk (LinearMap.congr_fun (map_smul ρ c a) x.1)⟩

private lemma actMod_ext {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] {ρ : A →ₐ[k] Module.End k V}
    {x y : ActMod ρ} (h : x.1 = y.1) : x = y := by cases x; cases y; exact congrArg _ h

private def mmStdAct (k : Type u) [CommRing k] {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    MultiMat k d →ₐ[k] Module.End k (Fin (d i) → k) where
  toFun a := Matrix.toLin' (a i)
  map_one' := Matrix.toLin'_one
  map_mul' a b := Matrix.toLin'_mul (a i) (b i)
  map_zero' := LinearMap.ext fun v => Matrix.zero_mulVec v
  map_add' a b := LinearMap.ext (Matrix.add_mulVec (a i) (b i))
  commutes' c := LinearMap.ext fun v => by simp [Algebra.algebraMap_eq_smul_one]

private abbrev MmStd (k : Type u) [CommRing k] {r : ℕ} (d : Fin r → ℕ) (i : Fin r) : Type u :=
  ActMod (mmStdAct k d i)

private lemma mmStd_finrank (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    Module.finrank k (MmStd k d i) = d i :=
  (actModEquiv _).finrank_eq.trans (Module.finrank_fin_fun k)

private lemma mmEU_smul_std {k : Type u} [CommRing k] {r : ℕ} {d : Fin r → ℕ} (i : Fin r)
    (p q : Fin (d i)) (v : MmStd k d i) : mmEU (k := k) i p q • v = v.1 q • ⟨Pi.single p 1⟩ :=
  congrArg ActMod.mk <| funext fun s => by
    change (mmEU (k := k) i p q i).mulVec v.1 s = v.1 q * (Pi.single p (1 : k) : Fin _ → k) s
    simp only [mmEU_apply_same, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
    by_cases hs : s = p
    · subst hs; simp
    · simp [hs, Ne.symm hs]

private abbrev mmRange (k : Type u) [CommRing k] {r : ℕ} (d : Fin r → ℕ) (M : Type v)
    [AddCommGroup M] [Module k M] [Module (MultiMat k d) M] [IsScalarTower k (MultiMat k d) M]
    (i : Fin r) (p : Fin (d i)) : Submodule k M :=
  LinearMap.range (algAct k (MultiMat k d) M (mmEU i p p))

private noncomputable def mmMult (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) (M : Type v)
    [AddCommGroup M] [Module k M] [Module (MultiMat k d) M] [IsScalarTower k (MultiMat k d) M]
    (i : Fin r) : ℕ := if h : 0 < d i then Module.finrank k (mmRange k d M i ⟨0, h⟩) else 0

private lemma mmMult_congr {k : Type u} [Field k] {r : ℕ} (d : Fin r → ℕ) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module k M] [Module (MultiMat k d) M] [IsScalarTower k (MultiMat k d) M]
    [AddCommGroup N] [Module k N] [Module (MultiMat k d) N] [IsScalarTower k (MultiMat k d) N]
    (e : M ≃ₗ[MultiMat k d] N) (i : Fin r) : mmMult k d M i = mmMult k d N i := by
  simp only [mmMult]; split_ifs with h
  · exact LinearEquiv.finrank_eq
      { toFun := fun x => ⟨e x.1, let ⟨m, hm⟩ := x.2; ⟨e m, (e.map_smul _ m).symm.trans (hm ▸ rfl)⟩⟩
        invFun := fun y =>
          ⟨e.symm y.1, let ⟨n, hn⟩ := y.2; ⟨e.symm n, (e.symm.map_smul _ n).symm.trans (hn ▸ rfl)⟩⟩
        map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun c x => Subtype.ext ((e.restrictScalars k).map_smul c x.1)
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  · rfl

private lemma mmMult_pi {k : Type u} [Field k] {r : ℕ} (d : Fin r → ℕ) {ι : Type*} [Fintype ι]
    (M : ι → Type v) [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)] [∀ s, Module.Finite k (M s)]
    [∀ s, Module (MultiMat k d) (M s)] [∀ s, IsScalarTower k (MultiMat k d) (M s)] (i : Fin r) :
    mmMult k d (∀ s, M s) i = ∑ s, mmMult k d (M s) i := by
  simp only [mmMult]; split_ifs
  · exact (LinearEquiv.finrank_eq
      { toFun := fun z s => ⟨z.1 s, let ⟨g, hg⟩ := z.2; ⟨g s, congrFun hg s⟩⟩
        invFun := fun g => ⟨fun s => (g s).1, fun s => (g s).2.choose,
          funext fun s => (g s).2.choose_spec⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans (Module.finrank_pi_fintype k)
  · simp

private lemma mmMult_std (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) (i j : Fin r) :
    mmMult k d (MmStd k d i) j = if j = i ∧ 0 < d i then 1 else 0 := by
  simp only [mmMult]; by_cases hji : j = i
  · subst hji; by_cases h : 0 < d j
    · simp only [dif_pos h, true_and, if_pos h, ← Module.finrank_self k]
      let p0 : Fin (d j) := ⟨0, h⟩; let v0 : MmStd k d j := ⟨Pi.single p0 1⟩
      have hv0 (c : k) : (c * v0.1 p0) • v0 = c • v0 := by simp [v0]
      exact LinearEquiv.finrank_eq
        { toFun := fun x => x.1.1 p0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun c => ⟨c • v0, c • v0, (mmEU_smul_std j p0 p0 _).trans (hv0 c)⟩
          left_inv := fun x => Subtype.ext <| by
            rcases x with ⟨_, v, rfl⟩
            change (mmEU (k := k) j p0 p0 • v).1 p0 • v0 = mmEU (k := k) j p0 p0 • v
            rw [mmEU_smul_std]; exact hv0 (v.1 p0)
          right_inv := fun c => by change c * v0.1 p0 = c; simp [v0] }
    · simp [h]
  · simp only [hji, false_and, if_false]; split_ifs with h
    · rw [mmRange, (LinearMap.ext fun v => congrArg ActMod.mk (by
        change (mmEU j ⟨0, h⟩ ⟨0, h⟩ i).mulVec v.1 = 0
        rw [mmEU_apply_ne (Ne.symm hji), Matrix.zero_mulVec]) : algAct k _ (MmStd k d i) _ = 0),
        LinearMap.range_zero, finrank_bot]
    · rfl

private noncomputable def mmHomStdEquiv (k : Type u) [Field k] {r : ℕ} {d : Fin r → ℕ} {i : Fin r}
    (h : 0 < d i) (M : Type v) [AddCommGroup M] [Module k M] [Module (MultiMat k d) M]
    [IsScalarTower k (MultiMat k d) M] :
    (MmStd k d i →ₗ[MultiMat k d] M) ≃ₗ[k] mmRange k d M i ⟨0, h⟩ :=
  let p0 : Fin (d i) := ⟨0, h⟩; let v0 : MmStd k d i := ⟨Pi.single p0 1⟩
  have hev (p) : mmEU i p p0 • v0 = ⟨Pi.single p 1⟩ :=
    (mmEU_smul_std i p p0 v0).trans (one_smul k _)
  { toFun := fun f => ⟨f v0, f v0, (f.map_smul (mmEU i p0 p0) v0).symm.trans (by rw [hev p0])⟩
    invFun := fun x =>
      { toFun := fun v => ∑ p, v.1 p • (mmEU (k := k) i p p0 • x.1)
        map_add' := fun v _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => add_smul (v.1 p) _ _
        map_smul' := fun a v => by
          open Finset in
          simp only [RingHom.id_apply, smul_sum, alg_smul_comm a, ← mul_smul, mm_mul_mmEU, sum_smul]
          rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
          change (∑ p, a i s p * v.1 p) • _ = _; simp [sum_smul, smul_assoc, smul_smul, mul_comm] }
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    left_inv := fun f => LinearMap.ext fun v => by
      have hv : v = ∑ p, v.1 p • (mmEU (k := k) i p p0 • v0) := by
        simp_rw [hev]; refine actMod_ext (funext fun q => ?_)
        change v.1 q = (actModEquiv (mmStdAct k d i) (∑ p, _)) q
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q
          (fun _ _ h => by simp [actModEquiv, h.symm]) (by simp)]; simp [actModEquiv]
      change ∑ p, v.1 p • (mmEU i p p0 • f v0) = f v; conv_rhs => rw [hv]; rw [map_sum]
      exact Finset.sum_congr rfl fun p _ =>
        (((f.restrictScalars k).map_smul _ _).trans (congrArg _ (f.map_smul _ _))).symm
    right_inv := fun x => Subtype.ext <| by
      rcases x with ⟨_, m, rfl⟩
      change ∑ p, (Pi.single p0 (1 : k) : Fin _ → k) p •
        (mmEU (k := k) i p p0 • (mmEU (k := k) i p0 p0 • m)) = _
      rw [Finset.sum_eq_single p0 (fun p _ hp => by simp [hp]) (by simp)]
      simp [← mul_smul, mmEU_mul_same]; rfl }

private noncomputable def mmModuleDecomp (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ)
    (M : Type v) [AddCommGroup M] [Module k M] [Module.Finite k M] [Module (MultiMat k d) M]
    [IsScalarTower k (MultiMat k d) M] :
    (∀ i : Fin r, Fin (mmMult k d M i) → MmStd k d i) ≃ₗ[MultiMat k d] M := by
  open Finset in
  let b (i) (h : 0 < d i) : Module.Basis (Fin (mmMult k d M i)) k (mmRange k d M i ⟨0, h⟩) :=
    (Module.finBasis k _).reindex (finCongr (dif_pos h : mmMult k d M i = _).symm)
  let phi : (∀ i, Fin (mmMult k d M i) → MmStd k d i) →ₗ[MultiMat k d] M :=
    { toFun := fun f => ∑ i, if h : 0 < d i then ∑ t, (mmHomStdEquiv k h M).symm (b i h t) (f i t)
                        else 0
      map_add' := fun _ _ => by
        rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ => ?_
        split_ifs <;> simp [sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, smul_sum]; refine sum_congr rfl fun _ _ => ?_
        split_ifs <;> simp [smul_sum] }
  have hmem (i) (h : 0 < d i) (p : Fin (d i)) (m : M) :
      mmEU (k := k) i ⟨0, h⟩ p • m ∈ mmRange k d M i ⟨0, h⟩ :=
    ⟨mmEU (k := k) i ⟨0, h⟩ p • m, by
      change mmEU (k := k) i ⟨0, h⟩ ⟨0, h⟩ • (mmEU (k := k) i ⟨0, h⟩ p • m) = _
      rw [← mul_smul, mmEU_mul_same, if_pos rfl]⟩
  let psi (m : M) (i) (t : Fin (mmMult k d M i)) : MmStd k d i :=
    ⟨fun p => if h : 0 < d i then (b i h).repr ⟨mmEU i ⟨0, h⟩ p • m, hmem i h p m⟩ t else 0⟩
  have hR : Function.RightInverse psi phi := fun m => by
    conv_rhs => rw [← one_smul (MultiMat k d) m, mm_one_eq_sum (k := k) (d := d), sum_smul]
    dsimp only [phi, LinearMap.coe_mk, AddHom.coe_mk]; refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < d i
    · rw [dif_pos h]; dsimp only [mmHomStdEquiv, LinearEquiv.coe_symm_mk, LinearMap.coe_mk,
        AddHom.coe_mk, psi]; simp only [dif_pos h, sum_smul]; rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      have hw := congrArg (mmEU (k := k) i p ⟨0, h⟩ • Subtype.val ·)
        ((b i h).sum_repr ⟨_, hmem i h p m⟩)
      simp only [Submodule.coe_sum, smul_sum, SetLike.val_smul, alg_smul_comm] at hw
      exact hw.trans (by rw [← mul_smul, mmEU_mul_same, if_pos rfl])
    · have : IsEmpty (Fin (d i)) := Nat.eq_zero_of_not_pos h ▸ Fin.isEmpty; simp [h]
  have hL : Function.LeftInverse psi phi := fun f => funext fun i => funext fun t =>
    congrArg ActMod.mk <| funext fun p => by
      have h : 0 < d i := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ p)
      have hmul : (⟨mmEU i ⟨0, h⟩ p • phi f, hmem i h p (phi f)⟩ : mmRange k d M i ⟨0, h⟩) =
          ∑ s, (f i s).1 p • b i h s := Subtype.ext <| by
        simp only [phi, mmHomStdEquiv, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk,
          smul_sum, Submodule.coe_sum, SetLike.val_smul]
        rw [sum_eq_single i (fun j _ hj => by
            split_ifs <;> simp [smul_sum, alg_smul_comm, ← mul_smul, mmEU_mul_ne hj.symm])
          (by simp), dif_pos h, smul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [smul_sum, sum_eq_single p (fun q _ hq => by
          simp [alg_smul_comm, ← mul_smul, mmEU_mul_same, hq.symm]) (by simp), alg_smul_comm]
        rcases b i h s with ⟨_, m, rfl⟩; congr 1
        change mmEU (k := k) i ⟨0, h⟩ p •
          (mmEU (k := k) i p ⟨0, h⟩ • (mmEU (k := k) i ⟨0, h⟩ ⟨0, h⟩ • m)) = _
        simp [← mul_smul, mmEU_mul_same]; rfl
      simp [dif_pos h, hmul, Finsupp.single_apply]
  exact LinearEquiv.ofBijective phi ⟨hL.injective, hR.surjective⟩

private lemma mm_finrank_eq_sum_mult {k : Type u} [Field k] {r : ℕ} (d : Fin r → ℕ) (M : Type v)
    [AddCommGroup M] [Module k M] [Module.Finite k M] [Module (MultiMat k d) M]
    [IsScalarTower k (MultiMat k d) M] :
    Module.finrank k M = ∑ i, mmMult k d M i * d i := by
  simp [← ((mmModuleDecomp k d M).restrictScalars k).finrank_eq, Module.finrank_pi_fintype,
    mmStd_finrank]

private lemma mm_iso_std_of_mult_eq_single {k : Type u} [Field k] {r : ℕ} {d : Fin r → ℕ}
    {M : Type v} [AddCommGroup M] [Module k M] [Module.Finite k M] [Module (MultiMat k d) M]
    [IsScalarTower k (MultiMat k d) M] {i : Fin r}
    (hmult : ∀ j, mmMult k d M j = if j = i then 1 else 0) :
    Nonempty (MmStd k d i ≃ₗ[MultiMat k d] M) :=
  ⟨({ toFun := fun v => Pi.single i fun _ => v, invFun := fun f => f i ⟨0, by simp [hmult]⟩
      map_add' := fun _ _ => by simp [← Pi.single_add]; rfl, left_inv := fun _ => by simp
      map_smul' := fun _ _ => by simp [← Pi.single_smul]; rfl
      right_inv := fun f => funext fun j => funext fun t => by
        by_cases hj : j = i
        · subst hj; rw [(Fin.ext (by have := (hmult j).trans (if_pos rfl); omega) :
            t = ⟨0, by simp [hmult]⟩)]; simp
        · exact Fin.elim0 ((by simp [hmult, hj] : mmMult k d M j = 0) ▸ t) } :
      MmStd k d i ≃ₗ[MultiMat k d] ∀ j, Fin (mmMult k d M j) → MmStd k d j).trans
    (mmModuleDecomp k d M)⟩

private lemma mmHom_finrank (k : Type u) [Field k] {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (M : Type v) (N : Type w) [AddCommGroup M] [Module k M] [Module.Finite k M]
    [Module (MultiMat k d) M] [IsScalarTower k (MultiMat k d) M] [AddCommGroup N] [Module k N]
    [Module.Finite k N] [Module (MultiMat k d) N] [IsScalarTower k (MultiMat k d) N] :
    Module.finrank k (M →ₗ[MultiMat k d] N) =
      ∑ i, mmMult k d M i * mmMult k d N i := by
  have : SMulCommClass (MultiMat k d) k N := .symm k _ N
  have e : (M →ₗ[MultiMat k d] N) ≃ₗ[k]
      ∀ s : Σ i, Fin (mmMult k d M i), MmStd k d s.1 →ₗ[MultiMat k d] N :=
    ((((mmModuleDecomp k d M).symm.congrLeft N k).trans
      (LinearMap.lsum _ (fun i => Fin (mmMult k d M i) → MmStd k d i) k).symm).trans
      (LinearEquiv.piCongrRight fun i =>
        (LinearMap.lsum _ (fun _ : Fin (mmMult k d M i) => MmStd k d i) k).symm)).trans
      (LinearEquiv.piCurry k fun i (_ : Fin (mmMult k d M i)) =>
        MmStd k d i →ₗ[MultiMat k d] N).symm
  have (s : Σ i, Fin (mmMult k d M i)) :=
    Module.Finite.equiv (mmHomStdEquiv k (hd s.1) N).symm
  have hf (i) : Module.finrank k (MmStd k d i →ₗ[MultiMat k d] N) = mmMult k d N i := by
    rw [(mmHomStdEquiv k (hd i) N).finrank_eq, mmMult, dif_pos (hd i)]
  simp [e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma, hf]

private structure FRing (r : ℕ) where
  mul : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  mul_assoc : ∀ i j l m,
    ∑ s : Fin r, mul i j s * mul s l m = ∑ s : Fin r, mul i s m * mul j l s
  one_mul : ∀ j m, mul one j m = if m = j then 1 else 0
  mul_one : ∀ i m, mul i one m = if m = i then 1 else 0
  dual_invol : ∀ i, dual (dual i) = i
  dual_left : ∀ i j, mul (dual i) j one = if i = j then 1 else 0
  dual_right : ∀ i j, mul i (dual j) one = if i = j then 1 else 0

private def FRingDimPres {r : ℕ} (d : Fin r → ℕ) (F : FRing r) : Prop :=
  d F.one = 1 ∧ (∀ i, d (F.dual i) = d i) ∧
    ∀ i j, ∑ l : Fin r, F.mul i j l * d l = d i * d j

private noncomputable def tensorActHom (k : Type u) (A : Type v) (M : Type w) (N : Type w')
    [CommRing k] [Ring A] [Bialgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] :
    A →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Algebra.TensorProduct.lift
    { toFun := fun a => (algAct k A M a).rTensor N, map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp, map_one' := by ext; simp [algAct]
      map_mul' := fun _ _ => by ext; simp [algAct]
      commutes' := fun _ => by ext; simp [algAct, TensorProduct.smul_tmul'] }
    { toFun := fun b => (algAct k A N b).lTensor M, map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp, map_one' := by ext; simp [algAct]
      map_mul' := fun _ _ => by ext; simp [algAct], commutes' := fun _ => by ext; simp [algAct] }
    fun _ _ => by ext; rfl).comp (Bialgebra.comulAlgHom k A)

private noncomputable abbrev HModTensor (k : Type u) (A : Type v) (M : Type w) (N : Type w')
    [CommRing k] [Ring A] [Bialgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] :=
  ActMod (tensorActHom k A M N)

private lemma tensorActHom_tmul {k : Type u} {A : Type v} {M : Type w} {N : Type w'} [CommRing k]
    [Ring A] [Bialgebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] (a : A) (m : M) (n : N) :
    tensorActHom k A M N a (m ⊗ₜ[k] n) =
      ∑ i ∈ (coRep k a).index, ((coRep k a).left i • m) ⊗ₜ[k] ((coRep k a).right i • n) := by
  rw [tensorActHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (coRep k a).eq, map_sum,
    LinearMap.sum_apply]; rfl

private noncomputable def dualActHom (k : Type u) (A : Type v) (M : Type w) [CommRing k] [Ring A]
    [HopfAlgebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    A →ₐ[k] Module.End k (Module.Dual k M) where
  toFun a := (algAct k A M (HopfAlgebra.antipode k a)).dualMap
  map_one' := LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [algAct]
  map_zero' := LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [algAct]
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [algAct]
  map_mul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => by
    simp [algAct, HopfAlgebra.antipode_mul_antidistrib]
  commutes' _ := LinearMap.ext fun _ => LinearMap.ext fun _ => by
    simp [algAct, Algebra.algebraMap_eq_smul_one]

private noncomputable abbrev HModDual (k : Type u) (A : Type v) (M : Type w) [CommRing k] [Ring A]
    [HopfAlgebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :=
  ActMod (dualActHom k A M)

private abbrev HModChar (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (g : A →ₐ[k] k) := ActMod ((Algebra.lmul k k).comp g)

private abbrev HModTwist {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (T : A →ₐ[k] A) (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] := ActMod ((algAct k A M).comp T)

private noncomputable def hopfLTwist {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g : A →ₐ[k] k) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    ((Algebra.TensorProduct.map g (.id k A)).comp (Bialgebra.comulAlgHom k A))

private noncomputable def hopfRTwist {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g : A →ₐ[k] k) : A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    ((Algebra.TensorProduct.map (.id k A) g).comp (Bialgebra.comulAlgHom k A))

private lemma hopfLTwist_apply {k : Type u} {A : Type v} [CommRing k] [Ring A] [Bialgebra k A]
    (g : A →ₐ[k] k) (a : A) :
    hopfLTwist g a = ∑ i ∈ (coRep k a).index, g ((coRep k a).left i) • (coRep k a).right i := by
  change Algebra.TensorProduct.lid k A ((Algebra.TensorProduct.map g _) (Coalgebra.comul a)) = _
  rw [← (coRep k a).eq, map_sum, map_sum]; rfl

private lemma hopfRTwist_apply {k : Type u} {A : Type v} [CommRing k] [Ring A] [Bialgebra k A]
    (g : A →ₐ[k] k) (a : A) :
    hopfRTwist g a = ∑ i ∈ (coRep k a).index, g ((coRep k a).right i) • (coRep k a).left i := by
  change Algebra.TensorProduct.rid k k A ((Algebra.TensorProduct.map _ g) (Coalgebra.comul a)) = _
  rw [← (coRep k a).eq, map_sum, map_sum]; rfl

private noncomputable def hModCharEquivStd (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ)
    (g : MultiMat k d →ₐ[k] k) : HModChar k g ≃ₗ[MultiMat k d] MmStd k d (mmAlgHomEquiv k d g).1 :=
  let s := mmAlgHomEquiv k d g; let p0 : Fin (d s.1) := ⟨0, s.2.symm ▸ Nat.one_pos⟩
  have hsub (p : Fin (d s.1)) : p = p0 := Fin.ext (by omega)
  { toFun := fun x => ⟨fun _ => x.1⟩, invFun := fun v => ⟨v.1 p0⟩, map_add' := fun _ _ => rfl
    left_inv := fun ⟨_⟩ => rfl, right_inv := fun v => congrArg _ <| funext fun p => by rw [hsub p]
    map_smul' := fun a x => congrArg ActMod.mk <| funext fun p => by
      change g a * x.1 = ∑ q, a s.1 p q * x.1
      rw [hsub p, Finset.sum_eq_single p0 (fun q _ hq => (hq (hsub q)).elim) (by simp)]
      exact congrArg (· * x.1) ((mm_algHom_exists k d g).choose_spec a) }

private noncomputable def hModCongr {k : Type u} {A : Type v} {M M' : Type w} {N N' : Type w'}
    [CommRing k] [Ring A] [Bialgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [AddCommGroup N'] [Module k N']
    [Module A N'] [IsScalarTower k A N'] (f : M ≃ₗ[A] M') (g : N ≃ₗ[A] N') :
    HModTensor k A M N ≃ₗ[A] HModTensor k A M' N' :=
  let fg := TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)
  { (((actModEquiv _).trans fg).trans (actModEquiv _).symm).toAddEquiv with
    map_smul' := fun a ⟨z⟩ => by
      exact actMod_ext (LinearMap.congr_fun (TensorProduct.ext'
      fun m n => by change _ = tensorActHom k A M' N' a (f m ⊗ₜ g n); simp [fg, tensorActHom_tmul] :
      fg.toLinearMap ∘ₗ tensorActHom k A M N a = tensorActHom k A M' N' a ∘ₗ fg.toLinearMap) z) }

private noncomputable def hModCharLeft {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g : A →ₐ[k] k) (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : HModTwist (hopfLTwist g) M ≃ₗ[A] HModTensor k A (HModChar k g) M :=
  open TensorProduct in let mkC : k → HModChar k g := ActMod.mk
  { toFun := fun x => ⟨mkC 1 ⊗ₜ x.1⟩, left_inv := fun ⟨m⟩ => actMod_ext (one_smul k m)
    invFun := fun z => ⟨TensorProduct.lid k M ((actModEquiv _).toLinearMap.rTensor M z.1)⟩
    map_add' := fun x y => congrArg ActMod.mk (tmul_add _ x.1 y.1)
    map_smul' := fun a ⟨m⟩ => congrArg ActMod.mk <| by
      change mkC 1 ⊗ₜ (hopfLTwist g a • m) = tensorActHom k A _ M a (mkC 1 ⊗ₜ m)
      simp only [hopfLTwist_apply, tensorActHom_tmul, Finset.sum_smul, tmul_sum, smul_assoc,
        ← smul_tmul]; rfl
    right_inv := fun ⟨z⟩ => congrArg ActMod.mk <| TensorProduct.inductionOn z
      (fun c m => by change mkC 1 ⊗ₜ (c.1 • m) = c ⊗ₜ m; rw [← smul_tmul]
                     exact congrArg (· ⊗ₜ m) (congrArg mkC (mul_one c.1)))
      fun _ _ h₁ h₂ => by dsimp only at h₁ h₂ ⊢; simp [tmul_add, h₁, h₂] }

private noncomputable def hModCharRight {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g : A →ₐ[k] k) (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : HModTwist (hopfRTwist g) M ≃ₗ[A] HModTensor k A M (HModChar k g) :=
  open TensorProduct in let mkC : k → HModChar k g := ActMod.mk
  { toFun := fun x => ⟨x.1 ⊗ₜ mkC 1⟩, left_inv := fun ⟨m⟩ => actMod_ext (one_smul k m)
    invFun := fun z => ⟨TensorProduct.rid k M ((actModEquiv _).toLinearMap.lTensor M z.1)⟩
    map_add' := fun x y => congrArg ActMod.mk (add_tmul x.1 y.1 _)
    map_smul' := fun a ⟨m⟩ => congrArg ActMod.mk <| by
      change (hopfRTwist g a • m) ⊗ₜ mkC 1 = tensorActHom k A M _ a (m ⊗ₜ mkC 1)
      simp only [hopfRTwist_apply, tensorActHom_tmul, Finset.sum_smul, sum_tmul, smul_assoc,
        smul_tmul]; rfl
    right_inv := fun ⟨z⟩ => congrArg ActMod.mk <| TensorProduct.inductionOn z
      (fun m c => by change (c.1 • m) ⊗ₜ mkC 1 = m ⊗ₜ c; rw [smul_tmul]
                     exact congrArg (m ⊗ₜ ·) (congrArg mkC (mul_one c.1)))
      fun _ _ h₁ h₂ => by dsimp only at h₁ h₂ ⊢; simp [add_tmul, h₁, h₂] }

private noncomputable def piTensorLeft (k : Type u) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type w) (N : Type w') [CommRing k] [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)]
    [AddCommGroup N] [Module k N] : (∀ s, M s) ⊗[k] N ≃ₗ[k] ∀ s, M s ⊗[k] N := by
  open Finset LinearMap in
  refine LinearEquiv.ofLinearMap (pi fun s => (proj s).rTensor N)
    { toFun := fun g => ∑ s, (single k M s).rTensor N (g s)
      map_add' := fun _ _ => by simp [sum_add_distrib], map_smul' := fun _ _ => by simp [smul_sum] }
    (ext fun g => funext fun s => ?_) (TensorProduct.ext' fun f n => ?_)
  · simp only [comp_apply, pi_apply, coe_mk, AddHom.coe_mk, map_sum, id_apply]
    exact (sum_eq_single s (fun t _ h => LinearMap.congr_fun (TensorProduct.ext' fun _ _ => by
        simp [Pi.single_eq_of_ne h.symm] : (proj s).rTensor N ∘ₗ (single k M t).rTensor N = 0)
      (g t)) (by simp)).trans (LinearMap.congr_fun (TensorProduct.ext' fun _ _ => by simp :
        (proj s).rTensor N ∘ₗ (single k M s).rTensor N = .id) (g s))
  · simpa [← TensorProduct.sum_tmul] using
      congrArg (· ⊗ₜ[k] n) (funext fun s => by simp [Finset.sum_apply])

private noncomputable def hModPiLeft {k : Type u} {A : Type v} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ι → Type w) (N : Type w') [CommRing k] [Ring A] [Bialgebra k A]
    [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)] [∀ s, Module A (M s)]
    [∀ s, IsScalarTower k A (M s)] [AddCommGroup N] [Module k N] [Module A N]
    [IsScalarTower k A N] : HModTensor k A (∀ s, M s) N ≃ₗ[A] ∀ s, HModTensor k A (M s) N :=
  { (((actModEquiv _).trans (piTensorLeft k M N)).trans
      (LinearEquiv.piCongrRight fun _ => (actModEquiv _).symm)).toAddEquiv with
    map_smul' := fun a ⟨z⟩ => funext fun s => by
      exact actMod_ext (LinearMap.congr_fun (TensorProduct.ext' fun f n => by
        change _ = tensorActHom k A (M s) N a (f s ⊗ₜ n); simp [tensorActHom_tmul] :
        (LinearMap.proj s).rTensor N ∘ₗ tensorActHom k A _ N a =
          tensorActHom k A (M s) N a ∘ₗ (LinearMap.proj s).rTensor N) z) }

private noncomputable def hModPiRight {k : Type u} {A : Type v} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Type w) (N : ι → Type w') [CommRing k] [Ring A] [Bialgebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [∀ s, AddCommGroup (N s)]
    [∀ s, Module k (N s)] [∀ s, Module A (N s)] [∀ s, IsScalarTower k A (N s)] :
    HModTensor k A M (∀ s, N s) ≃ₗ[A] ∀ s, HModTensor k A M (N s) :=
  let ps (s : ι) : M ⊗[k] (∀ t, N t) →ₗ[k] M ⊗[k] N s := (TensorProduct.comm k (N s) M).toLinearMap
    ∘ₗ (LinearMap.proj s).rTensor M ∘ₗ (TensorProduct.comm k M _).toLinearMap
  { (((actModEquiv _).trans ((TensorProduct.comm k M _).trans (piTensorLeft k N M))).trans
      (LinearEquiv.piCongrRight fun s =>
        (TensorProduct.comm k (N s) M).trans (actModEquiv _).symm)).toAddEquiv with
    map_smul' := fun a ⟨z⟩ => funext fun s => by
      exact actMod_ext (LinearMap.congr_fun (TensorProduct.ext' fun m f => by
        change _ = tensorActHom k A M (N s) a (m ⊗ₜ f s); simp [ps, tensorActHom_tmul] :
        ps s ∘ₗ tensorActHom k A M _ a = tensorActHom k A M (N s) a ∘ₗ ps s) z) }

private noncomputable def hopfDualHomLeft {k : Type u} {A : Type v} (P : Type w) (N : Type w')
    [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup P] [Module k P] [Module A P]
    [IsScalarTower k A P] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] :
    (HModTensor k A P N →ₗ[A] HModChar k (Bialgebra.counitAlgHom k A)) ≃ₗ[k]
      (P →ₗ[A] HModDual k A N) := by
  open Finset TensorProduct HopfAlgebra in
  let eps := Bialgebra.counitAlgHom k A
  let unβ (β : HModTensor k A P N →ₗ[A] HModChar k eps) : P ⊗[k] N →ₗ[k] k :=
    (actModEquiv _).toLinearMap ∘ₗ β.restrictScalars k ∘ₗ (actModEquiv _).symm.toLinearMap
  have hβ (β) (x : A) (p : P) (n : N) :
      ∑ i ∈ (coRep k x).index, unβ β (((coRep k x).left i • p) ⊗ₜ ((coRep k x).right i • n)) =
        Coalgebra.counit (R := k) x • unβ β (p ⊗ₜ n) := by
    rw [← map_sum, ← tensorActHom_tmul]; exact congrArg (·.1) (β.map_smul x ⟨p ⊗ₜ n⟩)
  have hfwd (β) (a : A) (p : P) (n : N) :
      unβ β ((a • p) ⊗ₜ n) = unβ β (p ⊗ₜ (antipode k a • n)) := by
    let T := unβ β ∘ₗ map ((algAct k A P).toLinearMap.flip p)
      ((algAct k A N).toLinearMap.flip n ∘ₗ LinearMap.mul' k A ∘ₗ (antipode k).lTensor A)
    have hT (x y z : A) : T (x ⊗ₜ (y ⊗ₜ z)) = unβ β ((x • p) ⊗ₜ ((y * antipode k z) • n)) := rfl
    have hc := sum_coassoc T a; simp_rw [hT] at hc; refine Eq.trans ?_ (hc.symm.trans ?_)
    · symm; simp_rw [← map_sum (unβ β), ← tmul_sum, ← sum_smul,
        sum_mul_antipode_eq_algebraMap_counit, algebraMap_smul, tmul_smul, smul_tmul',
        ← smul_assoc]
      rw [← sum_tmul, ← sum_smul, sum_counit_right]
    · simp_rw [mul_smul, hβ, ← map_smul (unβ β), ← tmul_smul, ← smul_assoc,
        ← map_smul (antipode k), ← map_sum (unβ β), ← tmul_sum, ← sum_smul, ← map_sum (antipode k),
        sum_counit_left]
  let toF (β) : P →ₗ[A] HModDual k A N :=
    { toFun := fun p => ⟨unβ β ∘ₗ mk k P N p⟩
      map_add' := fun _ _ => congrArg ActMod.mk (by ext; simp)
      map_smul' := fun a p => congrArg ActMod.mk (LinearMap.ext (hfwd β a p)) }
  let mkEv (F : P →ₗ[A] HModDual k A N) := lift ((actModEquiv _).toLinearMap ∘ₗ F.restrictScalars k)
  exact
    { toFun := toF, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      right_inv := fun _ => rfl
      left_inv := fun β => LinearMap.ext fun ⟨z⟩ => by
        exact actMod_ext
          (LinearMap.congr_fun (ext' fun _ _ => rfl : mkEv (toF β) = unβ β) z)
      invFun := fun F =>
        { toFun := fun x => ⟨mkEv F x.1⟩
          map_add' := fun x y => congrArg ActMod.mk (map_add (mkEv F) x.1 y.1)
          map_smul' := fun a ⟨z⟩ => congrArg ActMod.mk <| by
            change mkEv F (tensorActHom k A P N a z) = Coalgebra.counit a * mkEv F z
            refine TensorProduct.inductionOn z (fun p n => ?_) fun _ _ h₁ h₂ => by
              simp only [map_add, mul_add, h₁, h₂]
            have hda (x : A) (φ : HModDual k A N) (y) : (x • φ).1 y = φ.1 (antipode k x • y) := rfl
            rw [tensorActHom_tmul, map_sum]
            change ∑ i ∈ _, (F (_ • p)).1 (_ • n) = _ * (F p).1 n
            simp_rw [F.map_smul, hda, ← mul_smul, ← map_sum, ← sum_smul,
              sum_antipode_mul_eq_algebraMap_counit, algebraMap_smul, map_smul, smul_eq_mul] } }

private noncomputable def hopfDualHomRight {k : Type u} {A : Type v} (M : Type w) (N : Type w')
    [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M] [Module.Finite k M]
    [Module A M] [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module.Finite k N]
    [Module A N] [IsScalarTower k A N] :
    (HModChar k (Bialgebra.counitAlgHom k A) →ₗ[A] HModTensor k A N (HModDual k A M)) ≃ₗ[k]
      (M →ₗ[A] N) := by
  open Finset TensorProduct HopfAlgebra in
  let mkC : k → HModChar k (Bialgebra.counitAlgHom k A) := ActMod.mk
  let e0 : N ⊗[k] HModDual k A M ≃ₗ[k] (M →ₗ[k] N) :=
    ((congr (.refl k N) (actModEquiv (dualActHom k A M))).trans
      (TensorProduct.comm k N (Module.Dual k M))).trans (dualTensorHomEquiv k M N)
  let ev : HModTensor k A N (HModDual k A M) ≃ₗ[k] (M →ₗ[k] N) :=
    (actModEquiv (tensorActHom k A N (HModDual k A M))).trans e0
  have hev (a : A) (z) (m : M) : ev (a • z) m = ∑ i ∈ (coRep k a).index,
      (coRep k a).left i • ev z (antipode k ((coRep k a).right i) • m) := by
    rcases z with ⟨w⟩
    refine TensorProduct.inductionOn w
      (fun n φ => ?_)
      fun w₁ w₂ h₁ h₂ => by
        change ev (a • (⟨w₁⟩ + ⟨w₂⟩)) m = ∑ i ∈ _, _ • ev (⟨w₁⟩ + ⟨w₂⟩) _
        simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂, sum_add_distrib]
    change e0 (tensorActHom k A N (HModDual k A M) a (n ⊗ₜ φ)) m = _
    rw [tensorActHom_tmul, map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun _ _ => (alg_smul_comm _ (φ.1 _) n).symm
  have hfwd (α : HModChar k (Bialgebra.counitAlgHom k A) →ₗ[A] _) (a : A) (m : M) :
      ev (α (mkC 1)) (a • m) = a • ev (α (mkC 1)) m := by
    let z := α (mkC 1)
    let T := (lift <| LinearMap.mk₂ k (fun x y : A => x • ev z (y • m))
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
      (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [smul_assoc, alg_smul_comm])) ∘ₗ
      (LinearMap.mul' k A ∘ₗ (antipode k).rTensor A).lTensor A
    have hT (x y w : A) : T (x ⊗ₜ (y ⊗ₜ w)) = x • ev z ((antipode k y * w) • m) := rfl
    have hz (x : A) (q) : ev (x • z) q = Coalgebra.counit (R := k) x • ev z q := by
      have h1 : α (Coalgebra.counit (R := k) x • mkC 1) = Coalgebra.counit (R := k) x • z :=
        (α.restrictScalars k).map_smul _ (mkC 1)
      simpa only [map_smul, LinearMap.smul_apply] using
        congr($(congrArg ev ((α.map_smul x (mkC 1)).symm.trans h1)) q)
    have hc := sum_coassoc T a; simp_rw [hT] at hc; refine Eq.trans ?_ (hc.trans ?_)
    · symm; simp_rw [mul_smul, ← hev, hz, ← (ev z).map_smul, ← smul_assoc, ← map_sum (ev z),
        ← sum_smul, sum_counit_left]; rfl
    · simp_rw [← smul_sum, ← map_sum (ev z), ← sum_smul, sum_antipode_mul_eq_algebraMap_counit,
        algebraMap_smul, (ev z).map_smul, alg_smul_comm, ← smul_assoc, ← sum_smul, sum_counit_right]
      rfl
  have hinv (f : M →ₗ[A] N) (a : A) :
      a • ev.symm (f.restrictScalars k) =
        Coalgebra.counit (R := k) a • ev.symm (f.restrictScalars k) :=
    ev.injective <| LinearMap.ext fun m => by
      let fk := f.restrictScalars k; rw [hev, map_smul, ev.apply_symm_apply, LinearMap.smul_apply]
      change ∑ i ∈ _, _ • f (_ • m) = Coalgebra.counit (R := k) a • fk m
      simp_rw [← f.map_smul, ← mul_smul]; change ∑ i ∈ _, fk (_ • m) = _
      rw [← map_sum fk, ← sum_smul, sum_mul_antipode_eq_algebraMap_counit, algebraMap_smul,
        map_smul]
  exact
    { toFun := fun α => { (ev (α (mkC 1))).toAddHom with map_smul' := hfwd α }
      invFun := fun f =>
        { toFun := fun c => c.1 • ev.symm (f.restrictScalars k)
          map_add' := fun c₁ c₂ => add_smul c₁.1 c₂.1 _
          map_smul' := fun a c => by
            change (_ * c.1) • _ = a • _; rw [alg_smul_comm, hinv f a, smul_smul, mul_comm]; rfl }
      map_add' := fun x y => LinearMap.ext fun m => congr($(map_add ev (x _) (y _)) m)
      map_smul' := fun c x => LinearMap.ext fun m => congr($(map_smul ev c (x _)) m)
      left_inv := fun α => LinearMap.ext fun c => by
        change c.1 • ev.symm (ev (α (mkC 1))) = α c
        rw [ev.symm_apply_apply]
        exact ((α.restrictScalars k).map_smul c.1 (mkC 1)).symm.trans
          (congrArg (α ∘ mkC) (mul_one c.1))
      right_inv := fun f => LinearMap.ext fun m => by
        change ev ((1 : k) • ev.symm (f.restrictScalars k)) m = f m
        rw [one_smul, ev.apply_symm_apply]; rfl }

private class PlainHopf (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A]
    extends Coalgebra k A where
  antipode : A →ₗ[k] A
  hcu : counit 1 = 1 ∧ ∀ a b, counit (a * b) = counit a * counit b
  hcm : comul 1 = 1 ∧ ∀ a b, comul (a * b) = comul a * comul b
  antipode_l : LinearMap.mul' k A ∘ₗ antipode.rTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit
  antipode_r : LinearMap.mul' k A ∘ₗ antipode.lTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit

private instance plainHopfInst {k : Type u} [CommRing k] {r : ℕ} {d : Fin r → ℕ}
    [H : PlainHopf k (MultiMat k d)] : HopfAlgebra k (MultiMat k d) :=
  { H.toCoalgebra, (inferInstance : Algebra k (MultiMat k d)) with
    counit_one := H.hcu.1, mul_compr₂_counit := LinearMap.ext₂ H.hcu.2, antipode := H.antipode
    comul_one := H.hcm.1, mul_compr₂_comul := LinearMap.ext₂ H.hcm.2
    mul_antipode_rTensor_comul := H.antipode_l, mul_antipode_lTensor_comul := H.antipode_r }

private lemma plainHopf_of_hasHopf {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [instA : Algebra k A] (h : HasHopf k A) : Nonempty (PlainHopf k A) := by
  rcases h with ⟨H, rfl⟩
  exact ⟨{ H.toCoalgebra with antipode := H.antipode
                              hcu := ⟨@Bialgebra.counit_one k A _ _ H.toBialgebra,
                                @Bialgebra.counit_mul k A _ _ H.toBialgebra⟩
                              hcm := ⟨@Bialgebra.comul_one k A _ _ H.toBialgebra,
                                @Bialgebra.comul_mul k A _ _ H.toBialgebra⟩
                              antipode_l := H.mul_antipode_rTensor_comul
                              antipode_r := H.mul_antipode_lTensor_comul }⟩

private lemma nat_eq_single_of_sum_le_one {r : ℕ} {f : Fin r → ℕ} (hle : ∑ s, f s ≤ 1)
    (hne : ∑ s, f s ≠ 0) : ∃ j, ∀ l, f l = if l = j then 1 else 0 := by
  open Finset in
  obtain ⟨j, hj, _⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨j, fun l => ?_⟩; by_cases h : l = j
  · have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj; subst h; rw [if_pos rfl]; omega
  · have := add_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj (mem_univ l) (Ne.symm h)
    rw [if_neg h]; omega

private noncomputable def hModAssoc (k : Type u) (A : Type v) (M N P : Type u) [CommRing k]
    [Ring A] [Bialgebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [AddCommGroup P] [Module k P]
    [Module A P] [IsScalarTower k A P] :
    HModTensor k A (HModTensor k A M N) P ≃ₗ[A] HModTensor k A M (HModTensor k A N P) :=
  open TensorProduct in
  let mkL : M ⊗[k] N ≃ₗ[k] HModTensor k A M N := (actModEquiv (tensorActHom k A M N)).symm
  let mkR : N ⊗[k] P ≃ₗ[k] HModTensor k A N P := (actModEquiv (tensorActHom k A N P)).symm
  let e1 := (TensorProduct.congr mkL.symm (.refl k P)).trans (TensorProduct.assoc k M N P)
  let e2 := TensorProduct.congr (.refl k M) mkR
  let ea := e1.trans e2
  { toFun := fun x => ⟨ea x.1⟩, invFun := fun y => ⟨ea.symm y.1⟩
    left_inv := fun ⟨z⟩ => congrArg ActMod.mk (ea.symm_apply_apply z)
    right_inv := fun ⟨z⟩ => congrArg ActMod.mk (ea.apply_symm_apply z)
    map_add' := fun x y => congrArg ActMod.mk (map_add ea x.1 y.1)
    map_smul' := fun a ⟨z⟩ => actMod_ext <| by
      have h := LinearMap.congr_fun (TensorProduct.ext_threefold' fun x y p => by
        have h1 (b : A) (q) : ea ((b • (⟨x ⊗ₜ y⟩ : HModTensor k A M N)) ⊗ₜ q) =
            e2 (TensorProduct.assoc k M N P (tensorActHom k A M N b (x ⊗ₜ y) ⊗ₜ q)) := rfl
        have h2 (b : A) : b • (⟨y ⊗ₜ p⟩ : HModTensor k A N P) =
            mkR (tensorActHom k A N P b (y ⊗ₜ p)) := rfl
        change ea (tensorActHom k A _ P a (⟨x ⊗ₜ y⟩ ⊗ₜ p)) = tensorActHom k A M _ a (x ⊗ₜ ⟨y ⊗ₜ p⟩)
        simp only [tensorActHom_tmul, map_sum]
        simp_rw [h1, h2, tensorActHom_tmul, sum_tmul, map_sum, tmul_sum]
        exact sum_coassoc (map ((algAct k A M).toLinearMap.flip x)
          (mkR.toLinearMap ∘ₗ map ((algAct k A N).toLinearMap.flip y)
            ((algAct k A P).toLinearMap.flip p))) a :
        (ea.toLinearMap ∘ₗ tensorActHom k A _ P a) ∘ₗ e1.symm.toLinearMap =
          (tensorActHom k A M _ a ∘ₗ ea.toLinearMap) ∘ₗ e1.symm.toLinearMap) (e1 z)
      change ea (tensorActHom k A _ P a (e1.symm (e1 z))) =
        tensorActHom k A M _ a (ea (e1.symm (e1 z))) at h
      rwa [e1.symm_apply_apply] at h }

private lemma mmHopf_unit_mul (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    [PlainHopf k (MultiMat k d)] (i m : Fin r) :
    let u := (mmAlgHomEquiv k d (Bialgebra.counitAlgHom k (MultiMat k d))).1
    mmMult k d (HModTensor k (MultiMat k d) (MmStd k d u) (MmStd k d i)) m =
      (if m = i then 1 else 0) ∧
    mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d u)) m =
      (if m = i then 1 else 0) := by
  let eps := Bialgebra.counitAlgHom k (MultiMat k d)
  let hU : ∀ {A : Type u} [Ring A] [Bialgebra k A] (M : Type u) [AddCommGroup M] [Module k M]
      [Module A M] [IsScalarTower k A M],
      (M ≃ₗ[A] HModTensor k A (HModChar k (Bialgebra.counitAlgHom k A)) M) ×
      (M ≃ₗ[A] HModTensor k A M (HModChar k (Bialgebra.counitAlgHom k A))) := fun {A} _ _ M =>
    let e := Bialgebra.counitAlgHom k A
    let tw {T : A →ₐ[k] A} (hT : ∀ a, T a = a) : M ≃ₗ[A] HModTwist T M :=
      { toFun := ActMod.mk, invFun := ActMod.val, left_inv := fun _ => rfl,
        right_inv := fun ⟨_⟩ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun a x => congrArg ActMod.mk (congrArg (· • x) (hT a).symm) }
    ((tw fun a => (hopfLTwist_apply e a).trans (sum_counit_left a)).trans (hModCharLeft e M),
     (tw fun a => (hopfRTwist_apply e a).trans (sum_counit_right a)).trans (hModCharRight e M))
  let eC := hModCharEquivStd k d eps
  have h1 := (hU (MmStd k d i)).1.trans (hModCongr eC (.refl _ _))
  have h2 := (hU (MmStd k d i)).2.trans (hModCongr (.refl _ _) eC)
  exact ⟨(mmMult_congr d h1 m).symm.trans (by simp [mmMult_std, hd]),
    (mmMult_congr d h2 m).symm.trans (by simp [mmMult_std, hd])⟩

private lemma mmMult_tensor_l (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ)
    [PlainHopf k (MultiMat k d)] (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M]
    [Module (MultiMat k d) M] [IsScalarTower k (MultiMat k d) M] (j m : Fin r) :
    mmMult k d (HModTensor k (MultiMat k d) M (MmStd k d j)) m =
      ∑ s, mmMult k d M s *
        mmMult k d (HModTensor k (MultiMat k d) (MmStd k d s) (MmStd k d j)) m := by
  rw [← mmMult_congr d (hModCongr (mmModuleDecomp k d M) (.refl _ _)) m,
    mmMult_congr d (hModPiLeft _ _) m, mmMult_pi]
  exact Finset.sum_congr rfl fun _ _ => by rw [mmMult_congr d (hModPiLeft _ _) m, mmMult_pi]; simp

private lemma mmMult_tensor_r (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ)
    [PlainHopf k (MultiMat k d)] (i : Fin r) (N : Type u) [AddCommGroup N] [Module k N]
    [Module.Finite k N] [Module (MultiMat k d) N] [IsScalarTower k (MultiMat k d) N] (m : Fin r) :
    mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) N) m =
      ∑ s, mmMult k d N s *
        mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d s)) m := by
  rw [← mmMult_congr d (hModCongr (.refl _ _) (mmModuleDecomp k d N)) m,
    mmMult_congr d (hModPiRight _ _) m, mmMult_pi]
  exact Finset.sum_congr rfl fun _ _ => by rw [mmMult_congr d (hModPiRight _ _) m, mmMult_pi]; simp

private lemma mmHopf_dual_aux (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    [PlainHopf k (MultiMat k d)] :
    let u := (mmAlgHomEquiv k d (Bialgebra.counitAlgHom k (MultiMat k d))).1
    let mulFn (i j l) := mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d j)) l
    ∃ df : Fin r → Fin r, (∀ i, d (df i) = d i) ∧
      (∀ i j, mulFn (df i) j u = if i = j then 1 else 0) ∧
      (∀ i j, mulFn i (df j) u = if i = j then 1 else 0) ∧ ∀ i, df (df i) = i := by
  open Finset in
  let eps := Bialgebra.counitAlgHom k (MultiMat k d); let u := (mmAlgHomEquiv k d eps).1
  let mulFn (i j l) := mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d j)) l
  let dm (j) := HModDual k (MultiMat k d) (MmStd k d j)
  have hch (l) : mmMult k d (HModChar k (Bialgebra.counitAlgHom k (MultiMat k d))) l =
      if l = u then 1 else 0 := by
    rw [mmMult_congr d (hModCharEquivStd k d eps) l, mmMult_std]; simp [hd, u]
  have huL (P : Type u) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module (MultiMat k d) P] [IsScalarTower k (MultiMat k d) P] :
      mmMult k d P u = Module.finrank k (HModChar k eps →ₗ[MultiMat k d] P) := by
    rw [mmHom_finrank k hd]; simp [eps, hch]
  have huR (P : Type u) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module (MultiMat k d) P] [IsScalarTower k (MultiMat k d) P] :
      mmMult k d P u = Module.finrank k (P →ₗ[MultiMat k d] HModChar k eps) := by
    rw [mmHom_finrank k hd]; simp [eps, hch]
  have hRi (i j) : mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (dm j)) u =
      if i = j then 1 else 0 := by
    rw [huL, (hopfDualHomRight (MmStd k d j) (MmStd k d i)).finrank_eq, mmHom_finrank k hd]
    simp only [mmMult_std, hd, and_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]; rcases eq_or_ne i j with rfl | h; · rfl
    rw [if_neg h, if_neg (Ne.symm h)]
  have hdm_fr (j) : d j = ∑ l, mmMult k d (dm j) l * d l := by
    rw [← mm_finrank_eq_sum_mult d (dm j), (actModEquiv _).finrank_eq, Subspace.dual_finrank_eq,
      mmStd_finrank]
  have hne (j) : ∑ l, mmMult k d (dm j) l ≠ 0 := fun h0 => (hd j).ne' <| (hdm_fr j).trans <|
    sum_eq_zero fun l _ => by rw [sum_eq_zero_iff.mp h0 l (mem_univ l), zero_mul]
  have hcoev (j) : 1 ≤ ∑ l, mulFn l j u := by
    obtain ⟨s, hs, h0⟩ := exists_ne_zero_of_sum_ne_zero (hne j)
    have hpos : 0 < Module.finrank k (dm j →ₗ[MultiMat k d] dm j) :=
      (mmHom_finrank k hd (dm j) (dm j)).symm
      ▸ lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0))
        (single_le_sum (f := fun l => mmMult k d (dm j) l * mmMult k d (dm j) l)
          (fun _ _ => Nat.zero_le _) hs)
    rw [← (hopfDualHomLeft (dm j) (MmStd k d j)).finrank_eq, ← huR, mmMult_tensor_l] at hpos
    refine Nat.pos_of_ne_zero fun h0 => hpos.ne' <| sum_eq_zero fun l _ => ?_
    change _ * mulFn l j u = 0; rw [sum_eq_zero_iff.mp h0 l (mem_univ l), mul_zero]
  have hdual (i) : ∃ j, ∀ l, mmMult k d (dm i) l = if l = j then 1 else 0 := by
    have h1 : ∑ j, mmMult k d (dm i) j * ∑ l, mulFn l j u = 1 := by
      simp_rw [mul_sum]; rw [sum_comm]
      have hl (l) : ∑ j, mmMult k d (dm i) j * mulFn l j u = if l = i then 1 else 0 :=
        (mmMult_tensor_r k d l (dm i) u).symm.trans (hRi l i)
      simp [hl]
    exact nat_eq_single_of_sum_le_one
      (h1 ▸ sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (hcoev j)) (hne i)
  let df (i) := (hdual i).choose
  have hsp (i l) : mmMult k d (dm i) l = if l = df i then 1 else 0 := (hdual i).choose_spec l
  have hR (i j) : mulFn i (df j) u = if i = j then 1 else 0 :=
    (mmMult_congr d (hModCongr (.refl _ _) (mm_iso_std_of_mult_eq_single (hsp j)).some) u).trans
      (hRi i j)
  have hinj : Function.Injective df := fun i j h => by_contra fun hij => by
    have hr := hR i j; rw [← h, hR i i, if_pos rfl, if_neg hij] at hr; exact one_ne_zero hr
  have hL (i j) : mulFn (df i) j u = if i = j then 1 else 0 := by
    dsimp only [mulFn]
    rw [mmMult_congr d (hModCongr (mm_iso_std_of_mult_eq_single (hsp i)).some (.refl _ _)) u, huR,
      (hopfDualHomLeft (dm i) (MmStd k d j)).finrank_eq, mmHom_finrank k hd,
      sum_eq_single (df i) (fun l _ hl => by rw [hsp i l, if_neg hl, zero_mul]) (by simp),
      hsp i, if_pos rfl, one_mul, hsp j]
    rcases eq_or_ne i j with rfl | h; · rw [if_pos rfl, if_pos rfl]
    rw [if_neg (fun e => h (hinj e)), if_neg h]
  refine ⟨df, fun i => by simpa [hsp i] using (hdm_fr i).symm, hL, hR, fun i => ?_⟩
  obtain ⟨m, rfl⟩ := Finite.surjective_of_injective hinj i
  refine congrArg df (by_contra fun h => ?_)
  have hl := hL (df m) (df m); rw [if_pos rfl, hR, if_neg h] at hl; exact one_ne_zero hl.symm

private noncomputable def mmHopfFusionRing (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) [PlainHopf k (MultiMat k d)] :
    { F : FRing r // FRingDimPres d F ∧
      F.one = (mmAlgHomEquiv k d (Bialgebra.counitAlgHom k (MultiMat k d))).1 ∧
      ∀ i j l, F.mul i j l =
        mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d j)) l } :=
  let eps := Bialgebra.counitAlgHom k (MultiMat k d)
  let hd_ex := mmHopf_dual_aux k d hd
  ⟨{ mul := fun i j l => mmMult k d (HModTensor k (MultiMat k d) (MmStd k d i) (MmStd k d j)) l
     one := (mmAlgHomEquiv k d eps).1, dual := hd_ex.choose
     one_mul := fun j m => (mmHopf_unit_mul k d hd j m).1
     mul_one := fun i m => (mmHopf_unit_mul k d hd i m).2
     dual_left := hd_ex.choose_spec.2.1, dual_right := hd_ex.choose_spec.2.2.1
     dual_invol := hd_ex.choose_spec.2.2.2
     mul_assoc := fun i j l m => by
       have ha := mmMult_congr d
         (hModAssoc k (MultiMat k d) (MmStd k d i) (MmStd k d j) (MmStd k d l)) m
       rw [mmMult_tensor_l, mmMult_tensor_r] at ha
       exact ha.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _) },
    ⟨(mmAlgHomEquiv k d eps).2, hd_ex.choose_spec.1,
      fun i j => (mm_finrank_eq_sum_mult d _).symm.trans <| by
        rw [(actModEquiv _).finrank_eq, Module.finrank_tensorProduct, mmStd_finrank,
          mmStd_finrank]⟩, rfl, fun _ _ _ => rfl⟩

private theorem mm_fRing_of_hasHopf {k : Type u} [Field k] {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 0 < d i) (h : HasHopf k (MultiMat k d)) :
    ∃ F : FRing r, FRingDimPres d F :=
  let ⟨_⟩ := plainHopf_of_hasHopf h; ⟨_, (mmHopfFusionRing k d hd).2.1⟩

private noncomputable def hopfCharMul {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g h : A →ₐ[k] k) : A →ₐ[k] k :=
  (Algebra.TensorProduct.lmul' k (S := k)).comp
    ((Algebra.TensorProduct.map g h).comp (Bialgebra.comulAlgHom k A))

private lemma hopfChar_mul_apply {k : Type u} {A : Type v} [CommRing k] [Ring A] [Bialgebra k A]
    (g h : A →ₐ[k] k) (a : A) : hopfCharMul g h a =
      ∑ i ∈ (coRep k a).index, g ((coRep k a).left i) * h ((coRep k a).right i) := by
  change Algebra.TensorProduct.lmul' k ((Algebra.TensorProduct.map g h) (Coalgebra.comul a)) = _
  rw [← (coRep k a).eq, map_sum, map_sum]; rfl

private noncomputable instance hopfCharGroup {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [HopfAlgebra k A] : Group (A →ₐ[k] k) :=
  let toC (g : A →ₐ[k] k) : WithConv (A →ₗ[k] k) := .toConv g.toLinearMap
  have hmul (g h) : toC (hopfCharMul g h) = toC g * toC h :=
    LinearMap.convMul_def (toC g) (toC h) ▸
    congrArg WithConv.toConv (LinearMap.ext fun a => (hopfChar_mul_apply g h a).trans <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (coRep k a).eq, map_sum, map_sum]; rfl)
  have hone : toC (Bialgebra.counitAlgHom k A) = 1 :=
    LinearMap.convOne_def (R := k) (C := A) (A := k) ▸ congrArg WithConv.toConv (by ext; simp)
  have hinj {g h} (e : toC g = toC h) : g = h :=
    AlgHom.ext (LinearMap.congr_fun (congrArg WithConv.ofConv e))
  let invFn (g : A →ₐ[k] k) : A →ₐ[k] k :=
    { (g.toLinearMap ∘ₗ HopfAlgebra.antipode k).toAddMonoidHom with
      map_one' := by simp, commutes' := fun _ => by simp [Algebra.algebraMap_eq_smul_one]
      map_mul' := fun _ _ => by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm] }
  { mul := hopfCharMul, one := Bialgebra.counitAlgHom k A, inv := invFn
    mul_assoc := fun a b c => hinj <| by
      change toC (hopfCharMul (hopfCharMul a b) c) = toC (hopfCharMul a (hopfCharMul b c))
      simp only [hmul, mul_assoc]
    one_mul := fun a => hinj <| (hmul (Bialgebra.counitAlgHom k A) a).trans (by rw [hone, one_mul])
    mul_one := fun a => hinj <| (hmul a (Bialgebra.counitAlgHom k A)).trans (by rw [hone, mul_one])
    inv_mul_cancel := fun g => AlgHom.ext fun a => (hopfChar_mul_apply (invFn g) g a).trans <| by
      change ∑ i ∈ _, g (HopfAlgebra.antipode k _) * g _ = Coalgebra.counit a
      simp_rw [← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, g.commutes]
      rfl }

private lemma hopfLTwist_one {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A] :
    (hopfLTwist (1 : A →ₐ[k] k)).toLinearMap = .id :=
  LinearMap.ext fun a => (hopfLTwist_apply 1 a).trans (sum_counit_left a)

private lemma hopfRTwist_one {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A] :
    (hopfRTwist (1 : A →ₐ[k] k)).toLinearMap = .id :=
  LinearMap.ext fun a => (hopfRTwist_apply 1 a).trans (sum_counit_right a)

private lemma hopfLTwist_mul {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]
    (g h : A →ₐ[k] k) :
    (hopfLTwist g).toLinearMap ∘ₗ (hopfLTwist h).toLinearMap = (hopfLTwist (h * g)).toLinearMap :=
  LinearMap.ext fun a => by
    change hopfLTwist g (hopfLTwist h a) = hopfLTwist (hopfCharMul h g) a
    simpa [hopfLTwist_apply, hopfChar_mul_apply, Finset.sum_smul,
      Finset.smul_sum, mul_smul] using (sum_coassoc ((TensorProduct.lid k A).toLinearMap ∘ₗ
        g.toLinearMap.rTensor A ∘ₗ (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ
        h.toLinearMap.rTensor _) a).symm

private lemma hopfRTwist_mul {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]
    (g h : A →ₐ[k] k) :
    (hopfRTwist g).toLinearMap ∘ₗ (hopfRTwist h).toLinearMap = (hopfRTwist (g * h)).toLinearMap :=
  LinearMap.ext fun a => by
    change hopfRTwist g (hopfRTwist h a) = hopfRTwist (hopfCharMul g h) a
    simpa [hopfRTwist_apply, hopfChar_mul_apply, Finset.sum_smul,
      Finset.smul_sum, ← mul_smul, mul_comm] using sum_coassoc ((TensorProduct.rid k A).toLinearMap
        ∘ₗ g.toLinearMap.lTensor A ∘ₗ ((TensorProduct.rid k A).toLinearMap ∘ₗ
        h.toLinearMap.lTensor A).lTensor A) a

private lemma trace_eq_finrank_range_of_idem {k : Type u} {V : Type v} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (P : V →ₗ[k] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace k V P = Module.finrank k (LinearMap.range P) := by
  open LinearMap in
  have hpi (v) : P (P v) = P v := LinearMap.congr_fun hP v
  let e : (range P × ker P) ≃ₗ[k] V := LinearEquiv.ofLinearMap
    ((range P).subtype.coprod (ker P).subtype)
    { toFun := fun v => (⟨P v, v, rfl⟩, ⟨v - P v, by simp [hpi]⟩)
      map_add' := fun _ _ => by ext <;> simp [map_add]; abel
      map_smul' := fun _ _ => by ext <;> simp [smul_sub] }
    (by ext; simp) (ext fun ⟨⟨_, _, rfl⟩, _, hw⟩ => by ext <;> simp [hpi, mem_ker.mp hw])
  simpa [trace_conj', trace_prodMap'] using congrArg (trace k _) (ext fun ⟨⟨_, _, rfl⟩, _, hw⟩ => by
    ext <;> simp [e, LinearEquiv.conj_apply, hpi, mem_ker.mp hw] : e.symm.conj P = prodMap .id 0)

private lemma hopf_trace_zero_of_galois {k : Type u} {A : Type v} [Field k] [CharZero k] [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] {g : A →ₐ[k] k} (hg : g ≠ 1) {m : ℕ} (hm : 0 < m)
    {f : Module.End k A} (hpow : f ^ m = 1) (hcu : ∀ a, Coalgebra.counit (f a) = g a)
    {Q e e' : Module.End k (A ⊗[k] A)} (h1 : e ∘ₗ e' = .id) (h2 : e' ∘ₗ e = .id)
    (hQ : e ∘ₗ TensorProduct.map f f = Q ∘ₗ e)
    (htQ : LinearMap.trace k _ Q = Module.finrank k A * LinearMap.trace k A f) :
    LinearMap.trace k A f = 0 := by
  let θ : A ⊗[k] A ≃ₗ[k] A ⊗[k] A := LinearEquiv.ofLinearMap e e' h1 h2
  have hq := congrArg (LinearMap.trace k _) (LinearMap.ext fun z =>
    (congrArg Q (LinearMap.congr_fun h1 z).symm).trans (LinearMap.congr_fun hQ (e' z)).symm :
    Q = θ.conj (TensorProduct.map f f))
  rw [htQ, LinearMap.trace_conj', LinearMap.trace_tensorProduct'] at hq
  refine ((mul_eq_zero.mp (by linear_combination hq.symm : LinearMap.trace k A f *
    (LinearMap.trace k A f - Module.finrank k A) = 0)).imp id sub_eq_zero.mp).resolve_right
    fun htr => hg <| AlgHom.ext fun a => (hcu a).symm.trans <| congrArg Coalgebra.counit <|
      LinearMap.congr_fun (?_ : f = 1) a
  open Finset Polynomial Complex Real in
  let ω : ℂ := exp (((2 * π / m : ℝ) : ℂ) * I)
  have hωp (t : ℕ) : ω ^ t = exp (((2 * π * t / m : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hωm : ω ^ m = 1 := by
    rw [hωp, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]; push_cast
    exact exp_two_pi_mul_I
  have hωn (t : ℕ) : ‖ω ^ t‖ = 1 := by rw [norm_pow, norm_exp_ofReal_mul_I, one_pow]
  have hω_ne {t : ℕ} (h0 : t ≠ 0) (ht : t < m) (h1 : ω ^ t = 1) : False := by
    let φ : ℝ := π * t / m; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr := congrArg re ((hωp t).symm.trans h1); rw [exp_ofReal_mul_I_re, one_re] at hr
    have hcos : Real.cos (2 * φ) = 1 := (congrArg Real.cos (by dsimp only [φ]; ring)).trans hr
    have hsp := sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))) hmR)
      ((div_lt_iff₀ hmR).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr ht) pi_pos))
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.cos_two_mul φ, sq_pos_of_pos hsp]
  have hωi : IsIntegral ℚ ω := ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hωm]⟩
  let K := AlgebraicClosure k; let W := K ⊗[k] A; let F : Module.End K W := f.baseChange K
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root ((minpoly ℚ ω).map (algebraMap ℚ K)) <| by
    rw [degree_map_eq_of_injective (algebraMap ℚ K).injective]; exact (minpoly.degree_pos hωi).ne'
  have haev (R : Polynomial ℚ) : aeval ζ R = 0 ↔ aeval ω R = 0 := by
    rw [← minpoly.dvd_iff, ← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hωi)
      (by rwa [aeval_def, ← eval_map, ← IsRoot]) (minpoly.monic hωi), minpoly.dvd_iff]
  have hζ1 (t : ℕ) : ζ ^ t = 1 ↔ ω ^ t = 1 := by
    have h := haev (X ^ t - 1)
    rwa [map_sub, map_sub, map_pow, map_pow, aeval_X, aeval_X, map_one, map_one, sub_eq_zero,
      sub_eq_zero] at h
  have hζm : ζ ^ m = 1 := (hζ1 m).mpr hωm
  have hζ0 : ζ ≠ 0 := fun h0 => zero_ne_one (by rw [← hζm, h0, zero_pow hm.ne'])
  have hbc (j : ℕ) : F ^ j = (f ^ j).baseChange K := by
    induction j with | zero => ext; rfl | succ j ih => rw [pow_succ', pow_succ', ih]; ext; rfl
  have hFpow : F ^ m = 1 := by rw [hbc, hpow]; ext; rfl
  let E (t : ℕ) : Module.End K W := (m : K)⁻¹ • ∑ j ∈ range m, (ζ⁻¹ ^ t) ^ j • F ^ j
  have hFE (t : ℕ) : F * E t = ζ ^ t • E t := by
    simp only [E, mul_smul_comm, smul_comm (ζ ^ t) (m : K)⁻¹]; refine congrArg ((m : K)⁻¹ • ·) ?_
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [mul_sum, smul_sum, sum_range_succ, sum_range_succ']
    refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => by
      rw [mul_smul_comm, ← pow_succ', smul_smul, pow_succ' (ζ⁻¹ ^ t), ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero t hζ0), one_mul]) ?_
    rw [mul_smul_comm, ← pow_succ', hFpow, pow_zero, pow_zero, one_smul, ← pow_mul, inv_pow]
    exact congrArg (· • (1 : Module.End K W)) (inv_eq_of_mul_eq_one_right
      (by rw [← pow_add, ← mul_add_one, mul_comm t, pow_mul]; exact hζm.symm ▸ one_pow t))
  have hFjE (t j : ℕ) : F ^ j * E t = (ζ ^ t) ^ j • E t := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, hFE, smul_smul, ← pow_succ]
  have hEidem (t : ℕ) : E t ∘ₗ E t = E t := by
    change E t * E t = E t; conv_lhs => arg 1; simp only [E]
    simp [sum_mul, hFjE, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero t hζ0)),
      ← Nat.cast_smul_eq_nsmul K, hmK]
  have hsumE : ∑ t ∈ range m, E t = 1 := by
    simp only [E, ← smul_sum]; rw [sum_comm]; simp_rw [← sum_smul]
    have hgeom (j) (hj : j ∈ range m) : (∑ t ∈ range m, (ζ⁻¹ ^ t) ^ j) • F ^ j =
        if j = 0 then (m : K) • (1 : Module.End K W) else 0 := by
      split_ifs with h0
      · simp [h0]
      · suffices ∑ t ∈ range m, (ζ⁻¹ ^ j) ^ t = 0 by
          simp_rw [← pow_mul, mul_comm _ j, pow_mul]; rw [this, zero_smul]
        refine mul_right_cancel₀ (sub_ne_zero.mpr fun h1 : ζ⁻¹ ^ j = 1 =>
          hω_ne h0 (mem_range.mp hj) ((hζ1 j).mp (inv_eq_one.mp (by rwa [inv_pow] at h1)))) ?_
        rw [geom_sum_mul, zero_mul, ← pow_mul, mul_comm, pow_mul, inv_pow, hζm, inv_one, one_pow,
          sub_self]
    rw [sum_congr rfl hgeom, sum_ite_eq', if_pos (mem_range.mpr hm), smul_smul,
      inv_mul_cancel₀ hmK, one_smul]
  have hFsum : F = ∑ t ∈ range m, ζ ^ t • E t := by
    simpa [mul_sum, hFE] using congrArg (F * ·) hsumE.symm
  let dr (t : ℕ) := Module.finrank K (LinearMap.range (E t))
  have hdr : ∑ t ∈ range m, (dr t : K) * ζ ^ t = ∑ t ∈ range m, (dr t : K) := by
    have h1 := congrArg (LinearMap.trace K W) hsumE; have h2 := congrArg (LinearMap.trace K W) hFsum
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_one, mul_comm (ζ ^ _),
      fun t => trace_eq_finrank_range_of_idem (E t) (hEidem t)] at h1 h2
    exact h2.symm.trans <| (by rw [LinearMap.trace_baseChange, htr, map_natCast,
      Module.finrank_tensorProduct, Module.finrank_self, one_mul] : _ = (Module.finrank K W : K)
      ).trans h1.symm
  let Rp : Polynomial ℚ := ∑ t ∈ range m, C (dr t : ℚ) * (1 - X ^ t)
  have hzsum : ∑ t ∈ range m, (dr t : ℝ) * (1 - (ω ^ t).re) = 0 := by
    simpa [Rp] using congrArg re ((haev Rp).mp (by simp [Rp, mul_sub, sum_sub_distrib, hdr.symm]))
  have hE0 (t) (ht : t ∈ range m) (ht0 : t ≠ 0) : E t = 0 := by
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr ((re_le_norm _).trans_eq (hωn s)))).mp hzsum t ht) with hd0 | hre0
    · have hb := Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp hd0 : dr t = 0)
      exact LinearMap.ext fun w => (Submodule.mem_bot K).mp (hb ▸ ⟨w, rfl⟩)
    · have hr1 : (ω ^ t).re = 1 := by linarith
      have hns := normSq_eq_norm_sq (ω ^ t); rw [hωn t, one_pow, normSq_apply, hr1] at hns
      exact (hω_ne ht0 (mem_range.mp ht) (ext hr1 (mul_self_eq_zero.mp (by linarith)))).elim
  have h0m := mem_range.mpr hm
  have hF1 : F = 1 := by
    rw [hFsum, sum_eq_single 0 (fun t ht h => by simp [hE0 t ht h]) (by simp [h0m]), pow_zero,
      one_smul, ← hsumE, sum_eq_single 0 hE0 (by simp [h0m])]
  let b := Module.finBasis k A
  exact LinearMap.ext fun v => b.repr.injective <| Finsupp.ext fun i =>
    (algebraMap k K).injective <| by
      have h1 : (1 : K) ⊗ₜ[k] f v = 1 ⊗ₜ[k] v := LinearMap.congr_fun hF1 (1 ⊗ₜ[k] v)
      simpa [← Algebra.algebraMap_eq_smul_one] using
        congrArg ((TensorProduct.rid k K).toLinearMap ∘ₗ (b.coord i).lTensor K) h1

private theorem hopf_trace_lTwist_eq_zero {k : Type u} {A : Type v} [Field k] [CharZero k] [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] {g : A →ₐ[k] k} (hg : g ≠ 1) (hgsq : g * g = 1) :
    LinearMap.trace k A (hopfLTwist g).toLinearMap = 0 := by
  open Finset LinearMap TensorProduct Algebra.TensorProduct Coalgebra HopfAlgebra in
  let mkL (G : A →ₗ[k] A) : Module.End k (A ⊗[k] A) := mul' k _ ∘ₗ map
    (includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap (G.rTensor A ∘ₗ comul)
  have hcan (F G : A →ₗ[k] A) (hFG : ∀ y, ∑ i ∈ (coRep k y).index,
      F ((coRep k y).left i) * G ((coRep k y).right i) = algebraMap k A (counit y)) :
      mkL G ∘ₗ mkL F = .id := ext' fun a b => by
    let T := (mulLeft k a ∘ₗ mul' k A ∘ₗ map F G).rTensor A ∘ₗ
      (TensorProduct.assoc k A A A).symm.toLinearMap
    have hT (x y z : A) : T (x ⊗ₜ (y ⊗ₜ z)) = (a * (F x * G y)) ⊗ₜ[k] z := rfl
    have hc := sum_coassoc T b
    simp_rw [hT, ← sum_tmul, ← mul_sum, hFG, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_tmul, ← tmul_sum, sum_counit_left] at hc
    simp only [mkL, comp_apply, TensorProduct.map_tmul, mul'_apply, AlgHom.toLinearMap_apply,
      includeLeft_apply,
      id_apply, ← (coRep k b).eq, map_sum, rTensor_tmul, mul_sum, tmul_mul_tmul, one_mul]
    simp_rw [← (coRep k _).eq, map_sum, rTensor_tmul, mul_sum, tmul_mul_tmul, one_mul, mul_assoc]
    exact hc.symm
  let Lg := (hopfLTwist g).toLinearMap
  have hcm (b : A) : comul (hopfLTwist g b) = Lg.rTensor A (comul b) := by
    rw [← (coRep k b).eq, hopfLTwist_apply, map_sum, map_sum]
    simp only [Lg, rTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.map_smul]
    simp_rw [← (coRep k _).eq, hopfLTwist_apply, smul_sum, sum_tmul, smul_tmul']
    exact (sum_coassoc ((TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ g.toLinearMap.rTensor _)
      b).symm
  have ht (x y : A) : counit (R := k) (g x • y) = g (counit (R := k) y • x) := by simp [mul_comm]
  refine hopf_trace_zero_of_galois hg two_pos
    (by rw [sq, Module.End.mul_eq_comp, hopfLTwist_mul, hgsq, hopfLTwist_one]; rfl)
    (fun a => by rw [AlgHom.toLinearMap_apply, hopfLTwist_apply, map_sum]
                 simp_rw [ht, ← map_sum g, sum_counit_right])
    (Q := TensorProduct.map Lg .id) (e := mkL .id) (e' := mkL (antipode k))
    (hcan _ _ fun _ => sum_antipode_mul_eq_algebraMap_counit _)
    (hcan _ _ fun _ => sum_mul_antipode_eq_algebraMap_counit _) (ext' fun a b => ?_)
    (by rw [trace_tensorProduct', trace_id, mul_comm])
  change (hopfLTwist g a ⊗ₜ (1 : A)) * LinearMap.id.rTensor A (comul (hopfLTwist g b)) =
    TensorProduct.map Lg .id ((a ⊗ₜ 1) * LinearMap.id.rTensor A (comul b))
  simp [Lg, hcm, ← (coRep k b).eq, mul_sum]

private theorem hopf_trace_rTwist_eq_zero {k : Type u} {A : Type v} [Field k] [CharZero k] [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] {g : A →ₐ[k] k} (hg : g ≠ 1) {m : ℕ} (hm : 0 < m)
    (hgm : g ^ m = 1) : LinearMap.trace k A (hopfRTwist g).toLinearMap = 0 := by
  open Finset LinearMap TensorProduct Algebra.TensorProduct Coalgebra HopfAlgebra in
  let mkR (G : A →ₗ[k] A) : Module.End k (A ⊗[k] A) := mul' k _ ∘ₗ map (G.lTensor A ∘ₗ comul)
    (includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap
  have hcan (F G : A →ₗ[k] A) (hGF : ∀ y : A, ∑ i ∈ (coRep k y).index,
      G ((coRep k y).left i) * F ((coRep k y).right i) = algebraMap k A (counit y)) :
      mkR G ∘ₗ mkR F = .id := ext' fun a b => by
    let T := (mulRight k b ∘ₗ mul' k A ∘ₗ map G F).lTensor A
    have hT (x y z : A) : T (x ⊗ₜ (y ⊗ₜ z)) = x ⊗ₜ[k] (G y * F z * b) := rfl
    have hc := sum_coassoc T a
    simp_rw [hT, ← tmul_sum, ← sum_mul, hGF, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ← smul_tmul, ← sum_tmul, sum_counit_right] at hc
    simp only [mkR, comp_apply, TensorProduct.map_tmul, mul'_apply, AlgHom.toLinearMap_apply,
      includeRight_apply,
      id_apply, ← (coRep k a).eq, map_sum, lTensor_tmul, sum_mul, tmul_mul_tmul, mul_one]
    simp_rw [← (coRep k _).eq, map_sum, lTensor_tmul, sum_mul, tmul_mul_tmul, mul_one, ← mul_assoc]
    exact hc
  let Rg := (hopfRTwist g).toLinearMap
  have hpow (j : ℕ) : Rg ^ j = (hopfRTwist (g ^ j)).toLinearMap := by
    induction j with
    | zero => exact hopfRTwist_one.symm
    | succ j ih => rw [pow_succ, Module.End.mul_eq_comp, ih, hopfRTwist_mul, pow_succ]
  have hcm (a : A) : comul (hopfRTwist g a) = Rg.lTensor A (comul a) := by
    rw [← (coRep k a).eq, hopfRTwist_apply, map_sum, map_sum]
    simp only [Rg, lTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.map_smul]
    simp_rw [← (coRep k _).eq, hopfRTwist_apply, smul_sum, tmul_sum, ← tmul_smul]
    exact sum_coassoc (((TensorProduct.rid k A).toLinearMap ∘ₗ g.toLinearMap.lTensor A).lTensor A) a
  have ht (x y : A) : counit (R := k) (g y • x) = g (counit (R := k) x • y) := by simp [mul_comm]
  refine hopf_trace_zero_of_galois hg hm (by rw [hpow, hgm, hopfRTwist_one]; rfl)
    (fun a => by rw [AlgHom.toLinearMap_apply, hopfRTwist_apply, map_sum]
                 simp_rw [ht, ← map_sum g, sum_counit_left])
    (Q := TensorProduct.map .id Rg) (e := mkR .id) (e' := mkR (antipode k))
    (hcan _ _ fun _ => sum_mul_antipode_eq_algebraMap_counit _)
    (hcan _ _ fun _ => sum_antipode_mul_eq_algebraMap_counit _) (ext' fun a b => ?_)
    (by rw [trace_tensorProduct', trace_id])
  change LinearMap.id.lTensor A (comul (hopfRTwist g a)) * ((1 : A) ⊗ₜ hopfRTwist g b) =
    TensorProduct.map .id Rg (LinearMap.id.lTensor A (comul a) * (1 ⊗ₜ b))
  simp [Rg, hcm, ← (coRep k a).eq, sum_mul]

private theorem mm_card_one_dvd_finrank {k : Type u} [Field k] [CharZero k]
    {r : ℕ} (d : Fin r → ℕ) (h : HasHopf k (MultiMat k d)) :
    Fintype.card {i : Fin r // d i = 1} ∣ ∑ i : Fin r, d i ^ 2 := by
  open Finset in
  obtain ⟨_⟩ := plainHopf_of_hasHopf h
  let m := Fintype.card (MultiMat k d →ₐ[k] k)
  have hm : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : Module.End k (MultiMat k d) := (m : k)⁻¹ • ∑ g, (hopfRTwist g).toLinearMap
  have hsh (g : MultiMat k d →ₐ[k] k) : ∑ f, (hopfRTwist (f * g)).toLinearMap =
      ∑ f, (hopfRTwist f).toLinearMap := Fintype.sum_equiv (.mulRight g) _ _ fun _ => rfl
  have htr := trace_eq_finrank_range_of_idem P <| by
    change P * P = P
    simp only [P, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, Module.End.mul_eq_comp,
      hopfRTwist_mul, hsh, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    dsimp only [m]; rw [mul_inv_cancel₀ hm, mul_one]
  rw [map_smul, map_sum, sum_eq_single 1 (fun _ _ hg =>
      hopf_trace_rTwist_eq_zero hg Fintype.card_pos pow_card_eq_one) (by simp),
    hopfRTwist_one, LinearMap.trace_id, smul_eq_mul] at htr
  rw [← Fintype.card_congr (mmAlgHomEquiv k d), ← mm_finrank k d]
  exact ⟨_, (Nat.cast_injective (R := k) <| by
    rw [Nat.cast_mul, ← htr, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]).symm⟩

private lemma trace_eq_two_finrank_sub_of_invol {K : Type u} {W : Type v} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] {f : Module.End K W} (hf : f ∘ₗ f = .id) :
    (2 : K)⁻¹ * (Module.finrank K W + LinearMap.trace K W f) =
      Module.finrank K (LinearMap.range ((2 : K)⁻¹ • (.id + f))) := by
  have htr := trace_eq_finrank_range_of_idem ((2 : K)⁻¹ • (.id + f)) <| LinearMap.ext fun w => by
    have hw : f (f w) = w := LinearMap.congr_fun hf w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_smul, map_add, hw]
    rw [add_comm (f w) w, ← smul_add, ← two_smul K, smul_smul, smul_smul]; norm_num
  rwa [map_smul, map_add, LinearMap.trace_id, smul_eq_mul] at htr

private lemma mm_invol_twist_intertwiner {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (T : MultiMat K d →ₐ[K] MultiMat K d)
    (hT : T.toLinearMap ∘ₗ T.toLinearMap = .id)
    (htrT : LinearMap.trace K (MultiMat K d) T.toLinearMap = 0) (i : Fin r)
    (hfix_i : mmMult K d (HModTwist T (MmStd K d i)) i = 1) :
    ∃ f : Module.End K (MmStd K d i), f ∘ₗ f = .id ∧ (∀ a v, f (a • v) = T a • f v) ∧
      LinearMap.trace K (MmStd K d i) f = 0 := by
  open Finset LinearMap in
  have hTa (a) : T (T a) = a := LinearMap.congr_fun hT a
  have hdata (l : Fin r) : ∃ (sl : Fin r) (w : MmStd K d l ≃ₗ[K] MmStd K d sl),
      (sl = l ↔ mmMult K d (HModTwist T (MmStd K d l)) l = 1) ∧
      ∀ a v, w (a • v) = T a • w v := by
    let M := HModTwist T (MmStd K d l)
    let eEnd : (M →ₗ[MultiMat K d] M) ≃ₗ[K] Module.End (MultiMat K d) (MmStd K d l) :=
      { toFun := fun φ =>
          { toFun := fun v => (φ ⟨v⟩).1, map_add' := fun _ _ => congrArg ActMod.val (map_add φ _ _)
            map_smul' := fun a v => by
              have h := congrArg ActMod.val (φ.map_smul (T a) ⟨v⟩)
              change (φ ⟨T (T a) • v⟩).1 = T (T a) • (φ ⟨v⟩).1 at h; rwa [hTa] at h }
        invFun := fun ψ => { toFun := fun x => ⟨ψ x.1⟩
                             map_add' := fun x y => congrArg ActMod.mk (map_add ψ x.1 y.1)
                             map_smul' := fun a x => congrArg ActMod.mk (ψ.map_smul (T a) x.1) }
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hsq : ∑ s, mmMult K d M s * mmMult K d M s = 1 := by
      have h1 := mmMult_std K d l l
      simp only [mmMult, dif_pos (hd l), true_and, if_pos (hd l)] at h1
      rwa [← mmHom_finrank K hd M M, eEnd.finrank_eq, (mmHomStdEquiv K (hd l) _).finrank_eq]
    obtain ⟨sl, hsl⟩ := nat_eq_single_of_sum_le_one (f := mmMult K d M)
      (hsq ▸ sum_le_sum fun _ _ => Nat.le_mul_self _) fun h0 => one_ne_zero <| hsq.symm.trans <|
        sum_eq_zero fun s _ => by rw [sum_eq_zero_iff.mp h0 s (mem_univ s), mul_zero]
    let φA := (mm_iso_std_of_mult_eq_single hsl).some.symm
    refine ⟨sl, (actModEquiv _).symm.trans (φA.restrictScalars K),
      by rw [hsl l]; by_cases h : l = sl <;> simp [h, eq_comm], fun a v => ?_⟩
    have h := φA.map_smul (T a) ⟨v⟩; change φA ⟨T (T a) • v⟩ = T a • φA ⟨v⟩ at h; rwa [hTa] at h
  let sig (l) := (hdata l).choose; let w (l) := (hdata l).choose_spec.choose
  have hw (l) := (hdata l).choose_spec.choose_spec.2
  have hent (j a) (p q : Fin (d (sig j))) :
      T a (sig j) p q = (w j (a • (w j).symm ⟨Pi.single q 1⟩)).1 p := by
    let u : MmStd K d (sig j) := ⟨Pi.single q 1⟩
    have h1 := hw j a ((w j).symm u); rw [(w j).apply_symm_apply] at h1
    exact (by simp [u, Pi.single_apply] :
      _ = ∑ s, T a (sig j) p s * u.1 s).trans (congrFun (congrArg ActMod.val h1.symm) p)
  have hzero {j} {a : MultiMat K d} (ha : a j = 0) : T a (sig j) = 0 := Matrix.ext fun p q =>
    (hent j a p q).trans <| by
      have h0 : a • (w j).symm ⟨Pi.single q 1⟩ = 0 :=
        congrArg ActMod.mk (by change (a j).mulVec _ = 0; rw [ha, Matrix.zero_mulVec])
      rw [h0, map_zero]; rfl
  have hsig : Function.Injective sig := fun j₁ j₂ heq => by_contra fun hne => by
    let e1 : MultiMat K d := Pi.single j₁ 1
    have h1 : T e1 (sig j₁) = 1 := Matrix.ext fun p q => (hent _ _ _ _).trans <| by
      have h1s : e1 • (w j₁).symm ⟨Pi.single q 1⟩ = (w j₁).symm ⟨Pi.single q 1⟩ :=
        congrArg ActMod.mk (by change (e1 j₁).mulVec _ = _; simp [e1])
      rw [h1s, (w j₁).apply_symm_apply]; simp [Matrix.one_apply, Pi.single_apply]
    simpa using congrArg (fun M : Matrix _ _ K => M ⟨0, hd _⟩ ⟨0, hd _⟩)
      ((heq ▸ h1 : T e1 (sig j₂) = 1).symm.trans (hzero (Pi.single_eq_of_ne (Ne.symm hne) 1)))
  have hinv (l) (hl : sig l = l) :
      ∃ f : Module.End K (MmStd K d l), f ∘ₗ f = .id ∧ ∀ a v, f (a • v) = T a • f v := by
    obtain ⟨w0, hw0⟩ := (fun sl (e : sl = l) (wl : MmStd K d l ≃ₗ[K] MmStd K d sl)
      (hwl : ∀ a v, wl (a • v) = T a • wl v) => (by subst e; exact ⟨wl, hwl⟩ :
        ∃ w0 : MmStd K d l ≃ₗ[K] MmStd K d l, ∀ a v, w0 (a • v) = T a • w0 v)) _ hl (w l) (hw l)
    let p0 : Fin (d l) := ⟨0, hd l⟩; let v0 : MmStd K d l := ⟨Pi.single p0 1⟩
    let sqHom : Module.End (MultiMat K d) (MmStd K d l) :=
      { toFun := fun v => w0 (w0 v), map_add' := fun _ _ => by simp
        map_smul' := fun a v => (congrArg w0 (hw0 a v)).trans
          ((hw0 (T a) _).trans (congrArg (· • _) (hTa a))) }
    let c : K := (w0 (w0 v0)).1 p0
    have hc (v) : w0 (w0 v) = c • v := LinearMap.congr_fun ((mmHomStdEquiv K (hd l) _).injective <|
      Subtype.ext <| by have hf := sqHom.map_smul (mmEU l p0 p0) v0
                        rwa [(mmEU_smul_std l p0 p0 v0).trans (one_smul K _), mmEU_smul_std] at hf :
      sqHom = { toFun := (c • ·), map_add' := smul_add _
                map_smul' := fun a u => (alg_smul_comm a c u).symm }) v
    have hc0 : c ≠ 0 := fun h0 => by
      have hv := congrFun (congrArg ActMod.val (w0.injective <| w0.injective <|
        (hc v0).trans <| by rw [h0, zero_smul, ← map_zero w0, ← map_zero w0])) p0
      change (Pi.single p0 (1 : K) : Fin _ → K) p0 = 0 at hv; simp at hv
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    refine ⟨α⁻¹ • w0.toLinearMap, ext fun v => ?_, fun a v => by simp [hw0, alg_smul_comm]⟩
    simp only [comp_apply, LinearMap.smul_apply, map_smul, LinearEquiv.coe_coe, id_apply, hc v,
      smul_smul]
    rw [← mul_assoc, ← mul_inv, ← sq, hα, inv_mul_cancel₀ hc0, one_smul]
  have hblk (l : Fin r) : ∑ p, ∑ q, T (mmEU l p q) l p q =
      if h : sig l = l then trace K _ (hinv l h).choose ^ 2 else 0 := by
    split_ifs with h
    · let fl := (hinv l h).choose; obtain ⟨hsq, hact⟩ := (hinv l h).choose_spec
      have hdiag (p q : Fin (d l)) :
          T (mmEU l p q) l p q = (fl ⟨Pi.single p 1⟩).1 p * (fl ⟨Pi.single q 1⟩).1 q := by
        have ht := congrFun (congrArg ActMod.val (hact (mmEU l p q) (fl ⟨Pi.single q 1⟩))) p
        have hfl : fl (fl ⟨Pi.single q 1⟩) = ⟨Pi.single q 1⟩ := LinearMap.congr_fun hsq _
        rw [hfl, mmEU_smul_std, map_smul] at ht; refine Eq.trans ?_ (ht.symm.trans (mul_comm _ _))
        change _ = ∑ s, T (mmEU l p q) l p s * (Pi.single q (1 : K) : Fin _ → K) s
        simp [Pi.single_apply]
      have hftr : trace K _ fl = ∑ p, (fl ⟨Pi.single p 1⟩).1 p := by
        rw [trace_eq_matrix_trace K ((Pi.basisFun K _).map (actModEquiv _).symm)]; rfl
      simp_rw [hdiag, ← mul_sum, ← sum_mul, ← hftr, sq]; rfl
    · obtain ⟨j, hj⟩ := Finite.surjective_of_injective hsig l
      refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
      have h0 := hzero (mmEU_apply_ne (fun e : j = l => h (e ▸ hj)) p q)
      rw [hj] at h0; exact congrFun (congrFun h0 p) q
  let sInt (l : Fin r) : ℤ := if h : sig l = l then
    2 * Module.finrank K (range ((2 : K)⁻¹ • (.id + (hinv l h).choose))) - d l else 0
  have hsK (l) (h : sig l = l) : trace K _ (hinv l h).choose = sInt l := by
    have htr := trace_eq_two_finrank_sub_of_invol (hinv l h).choose_spec.1
    rw [mmStd_finrank] at htr; simp only [sInt, dif_pos h]; push_cast; linear_combination 2 * htr
  let mb := Module.Basis.ofEquivFun (ι := Σ l : Fin r, Fin (d l) × Fin (d l))
    { toFun := fun (x : MultiMat K d) s => x s.1 s.2.1 s.2.2, invFun := fun f l p q => f ⟨l, p, q⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hmb (l) (p q : Fin (d l)) : mb ⟨l, p, q⟩ = mmEU l p q := by
    ext j u v; have h := DFunLike.congr_fun (mb.repr_self ⟨l, p, q⟩) ⟨j, u, v⟩
    change mb ⟨l, p, q⟩ j u v = _ at h; rw [h, Finsupp.single_apply]
    by_cases hj : j = l
    · subst hj; simp [mmEU_apply_same, Matrix.single_apply, eq_comm]
    · rw [if_neg fun e => hj (congrArg Sigma.fst e).symm, mmEU_apply_ne hj]; rfl
  have hs0 : ∑ l, sInt l ^ 2 = 0 := Int.cast_eq_zero (α := K).mp <| by
    rw [Int.cast_sum, ← htrT, trace_eq_matrix_trace K mb, Matrix.trace]
    simp only [Matrix.diag, Fintype.sum_sigma, Fintype.sum_prod_type, toMatrix_apply, hmb]
    refine sum_congr rfl fun l _ => Eq.trans ?_ (hblk l).symm
    by_cases h : sig l = l
    · rw [dif_pos h, hsK l h, Int.cast_pow]
    · simp only [sInt, dif_neg h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Int.cast_zero]
  have hi : sig i = i := ((hdata i).choose_spec.choose_spec.1).mpr hfix_i
  exact ⟨(hinv i hi).choose, (hinv i hi).choose_spec.1, (hinv i hi).choose_spec.2,
    (hsK i hi).trans <| by rw [sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ =>
      sq_nonneg _).mp hs0 i (mem_univ i)), Int.cast_zero]⟩

private lemma mmMult_sub_le {k : Type u} [Field k] {r : ℕ} (d : Fin r → ℕ) {M : Type v}
    [AddCommGroup M] [Module k M] [Module.Finite k M] [Module (MultiMat k d) M]
    [IsScalarTower k (MultiMat k d) M] (W : Submodule (MultiMat k d) M) (l : Fin r) :
    mmMult k d W l ≤ mmMult k d M l := by
  simp only [mmMult]; split_ifs with h; swap; · exact le_rfl
  let f : mmRange k d W l ⟨0, h⟩ →ₗ[k] mmRange k d M l ⟨0, h⟩ :=
    { toFun := fun x => ⟨x.1.1, let ⟨w, hw⟩ := x.2; ⟨w.1, congrArg Subtype.val hw⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (·.1) e))

private theorem mm_middle_assoc_of_hasHopf {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hcard : Fintype.card {i : Fin r // d i = 1} = 2)
    (hH : HasHopf K (MultiMat K d)) :
    ∃ F : FRing r, FRingDimPres d F ∧
      ∃ e : Fin r, d e = 1 ∧ e ≠ F.one ∧
        ∀ i j : Fin r, F.mul i e i = 1 → F.mul e j j = 1 →
          ∃ c : Fin r → ℕ, (∀ l, c l ≤ F.mul i j l) ∧
            2 * (∑ l : Fin r, c l * d l) = d i * d j := by
  open LinearMap TensorProduct in
  obtain ⟨_⟩ := plainHopf_of_hasHopf hH
  let A := MultiMat K d
  have hGc : Fintype.card (A →ₐ[K] K) = 2 := (Fintype.card_congr (mmAlgHomEquiv K d)).trans hcard
  have : Nontrivial (A →ₐ[K] K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg1⟩ := exists_ne (1 : A →ₐ[K] K)
  have hgsq : g * g = 1 := by rw [← sq, ← hGc]; exact pow_card_eq_one
  have hLsq : (hopfLTwist g).toLinearMap ∘ₗ (hopfLTwist g).toLinearMap = .id := by
    rw [hopfLTwist_mul, hgsq, hopfLTwist_one]
  obtain ⟨F, hFd, hF1, hFm⟩ := mmHopfFusionRing K d hd
  refine ⟨F, hFd, (mmAlgHomEquiv K d g).1, (mmAlgHomEquiv K d g).2,
    fun he => hg1 ((mmAlgHomEquiv K d).injective (Subtype.ext (he.trans hF1))),
    fun i j hi hj => ?_⟩
  rw [hFm] at hi hj; simp_rw [hFm]
  obtain ⟨ti, hti_sq, hti_act, hti_tr⟩ := mm_invol_twist_intertwiner hd (hopfRTwist g)
    (by rw [hopfRTwist_mul, hgsq, hopfRTwist_one])
    (hopf_trace_rTwist_eq_zero hg1 two_pos (by rwa [sq])) i ((mmMult_congr d
      ((hModCharRight g _).trans (hModCongr (.refl A _) (hModCharEquivStd K d g))) i).trans hi)
  obtain ⟨uj, huj_sq, huj_act, _⟩ := mm_invol_twist_intertwiner hd (hopfLTwist g) hLsq
    (hopf_trace_lTwist_eq_zero hg1 hgsq) j ((mmMult_congr d
      ((hModCharLeft g _).trans (hModCongr (hModCharEquivStd K d g) (.refl A _))) j).trans hj)
  have hmid (a : A) : ∑ s ∈ (coRep K a).index, hopfRTwist g ((coRep K a).left s) ⊗ₜ[K]
      hopfLTwist g ((coRep K a).right s) = Coalgebra.comul a := by
    let q : A ⊗[K] (A ⊗[K] A) →ₗ[K] A ⊗[K] A := (hopfLTwist g).toLinearMap.lTensor A ∘ₗ
      ((TensorProduct.lid K A).toLinearMap ∘ₗ g.toLinearMap.rTensor A).lTensor A
    have hq (x y z : A) : q (x ⊗ₜ (y ⊗ₜ z)) = x ⊗ₜ hopfLTwist g (g y • z) := rfl
    have hL2 (b : A) : hopfLTwist g (∑ s ∈ (coRep K b).index,
        g ((coRep K b).left s) • (coRep K b).right s) = b :=
      (congrArg (hopfLTwist g) (hopfLTwist_apply g b).symm).trans (LinearMap.congr_fun hLsq b)
    have hc := sum_coassoc q a
    simp_rw [hq, ← tmul_sum, ← map_sum (hopfLTwist g), hL2, (coRep K a).eq] at hc
    simpa [q, hopfRTwist_apply, sum_tmul, smul_tmul] using hc
  let phiK := map ti uj; let projK : Module.End K _ := (2 : K)⁻¹ • (.id + phiK)
  have hphi (a : A) : phiK ∘ₗ tensorActHom K A _ _ a = tensorActHom K A _ _ a ∘ₗ phiK := ext'
    fun v w => by
      change phiK (tensorActHom K A _ _ a (v ⊗ₜ w)) = tensorActHom K A _ _ a (ti v ⊗ₜ uj w)
      simp only [phiK, tensorActHom_tmul, map_sum, map_tmul, hti_act, huj_act]
      have h := congrArg (map ((algAct K A _).toLinearMap.flip (ti v))
        ((algAct K A _).toLinearMap.flip (uj w))) (hmid a)
      rw [← (coRep K a).eq, map_sum, map_sum] at h; exact h
  let W := range ({ toFun := fun x => ⟨projK x.1⟩
                    map_add' := fun _ _ => congrArg ActMod.mk (map_add projK _ _)
                    map_smul' := fun a x => congrArg ActMod.mk <| by
                      change projK (tensorActHom K A _ _ a x.1) = tensorActHom K A _ _ a (projK x.1)
                      simp only [projK, LinearMap.smul_apply, LinearMap.add_apply, id_apply,
                        map_smul, map_add]
                      exact congrArg (fun u => (2 : K)⁻¹ • (tensorActHom K A _ _ a x.1 + u))
                        (LinearMap.congr_fun (hphi a) x.1) } :
    Module.End A (HModTensor K A (MmStd K d i) (MmStd K d j)))
  have := Module.Finite.of_injective (W.subtype.restrictScalars K) Subtype.val_injective
  have htr := trace_eq_two_finrank_sub_of_invol (f := phiK)
    (by rw [← map_comp, hti_sq, huj_sq, map_id])
  rw [trace_tensorProduct', hti_tr, zero_mul, add_zero, Module.finrank_tensorProduct,
    mmStd_finrank, mmStd_finrank] at htr
  have hWeq : Module.finrank K W = Module.finrank K (range projK) := LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1.1, let ⟨m, hm⟩ := x.2; ⟨m.1, congrArg ActMod.val hm⟩⟩
      invFun := fun y => ⟨⟨y.1⟩, let ⟨z, hz⟩ := y.2; ⟨⟨z⟩, congrArg ActMod.mk hz⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_⟩, _⟩ => rfl, right_inv := fun _ => rfl }
  refine ⟨mmMult K d W, mmMult_sub_le d W, ?_⟩
  rw [← mm_finrank_eq_sum_mult d W]; exact Nat.cast_injective (R := K) <| by
    rw [Nat.cast_mul, Nat.cast_ofNat, hWeq, ← htr, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
      one_mul]

private structure MatchedPair (B : Type v) (A : Type w) [Group B] [Group A] where
  lact : A → B → B
  ract : A → B → A
  lact_one : ∀ x, lact 1 x = x
  lact_mul : ∀ a a' x, lact (a * a') x = lact a (lact a' x)
  lact_unit : ∀ a, lact a 1 = 1
  ract_one : ∀ a, ract a 1 = a
  ract_mul : ∀ a x y, ract a (x * y) = ract (ract a x) y
  ract_unit : ∀ x, ract 1 x = 1
  compat_left : ∀ a x y, lact a (x * y) = lact a x * lact (ract a x) y
  compat_right : ∀ a a' x, ract (a * a') x = ract a (lact a' x) * ract a' x
private lemma mp_linv {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :
    M.lact a⁻¹ (M.lact a x) = x ∧ M.lact a (M.lact a⁻¹ x) = x :=
  ⟨by rw [← M.lact_mul, inv_mul_cancel, M.lact_one],
   by rw [← M.lact_mul, mul_inv_cancel, M.lact_one]⟩
private lemma mp_linj {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) :
    Function.Injective (M.lact a) := fun x y h => by
  rw [← (mp_linv M a x).1, h, (mp_linv M a y).1]
private lemma mp_iact {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :
    M.lact (M.ract a x) x⁻¹ = (M.lact a x)⁻¹ ∧ M.ract a⁻¹ x = (M.ract a (M.lact a⁻¹ x))⁻¹ :=
  ⟨mul_left_cancel <| by rw [← M.compat_left, mul_inv_cancel, M.lact_unit, mul_inv_cancel],
   mul_left_cancel <| by rw [← M.compat_right, mul_inv_cancel, M.ract_unit, mul_inv_cancel]⟩
private abbrev mpTw {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :=
  M.ract a (M.lact a⁻¹ x)
private def mpOfFact {G B A} [Group G] [Group B] [Group A] (ιB : B →* G) (ιA : A →* G)
    (f : G ≃ B × A) (hf : ∀ p, f.symm p = ιB p.1 * ιA p.2) : MatchedPair B A :=
  have hr (a x) : ιB (f (ιA a * ιB x)).1 * ιA (f (ιA a * ιB x)).2 = ιA a * ιB x := by
    rw [← hf, f.symm_apply_apply]
  have hu {x y a b} (h : ιB x * ιA a = ιB y * ιA b) : x = y ∧ a = b :=
    Prod.mk.inj <| f.symm.injective <| by rw [hf, hf, h]
  have h1 (x) := hu ((hr 1 x).trans (by simp)); have ha (a) := hu ((hr a 1).trans (by simp))
  have hL (a b x) : _ ∧ _ := by
    let p := f (ιA b * ιB x); let q := f (ιA a * ιB p.1)
    exact hu (y := q.1) (b := q.2 * p.2) <| (hr (a * b) x).trans <| by
      rw [ιA.map_mul, mul_assoc, ← hr b x, ← mul_assoc, ← hr a p.1, mul_assoc, ← ιA.map_mul]
  have hR (a x y) : _ ∧ _ := by
    let p := f (ιA a * ιB x); let q := f (ιA p.2 * ιB y)
    exact hu (y := p.1 * q.1) (b := q.2) <| (hr a (x * y)).trans <| by
      rw [ιB.map_mul, ← mul_assoc, ← hr a x, mul_assoc, ← hr p.2 y, ← mul_assoc, ← ιB.map_mul]
  ⟨fun a x => (f (ιA a * ιB x)).1, fun a x => (f (ιA a * ιB x)).2, fun x => (h1 x).1,
   fun a b x => (hL a b x).1, fun a => (ha a).1, fun a => (ha a).2, fun a x y => (hR a x y).2,
   fun x => (h1 x).2, fun a x y => (hR a x y).1, fun a b x => (hL a b x).2⟩
private structure Bicross (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) where
  val : B × A → k
private lemma bc_ext {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} {f g : Bicross k M} (h : f.val = g.val) : f = g := by
  cases f; cases g; exact congrArg Bicross.mk h
private instance bcAddCommGroup (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] : AddCommGroup (Bicross k M) where
  zero := ⟨0⟩; add f g := ⟨f.val + g.val⟩; neg f := ⟨-f.val⟩; sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩; zsmul n f := ⟨n • f.val⟩
  add_assoc _ _ _ := bc_ext (add_assoc _ _ _); zero_add _ := bc_ext (zero_add _)
  add_zero _ := bc_ext (add_zero _); add_comm _ _ := bc_ext (add_comm _ _)
  neg_add_cancel _ := bc_ext (neg_add_cancel _); sub_eq_add_neg _ _ := bc_ext (sub_eq_add_neg _ _)
  nsmul_zero _ := bc_ext (zero_smul _ _); nsmul_succ n f := bc_ext (succ_nsmul f.val n)
  zsmul_zero' _ := bc_ext (zero_smul _ _)
  zsmul_succ' n f := bc_ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := bc_ext (SubNegMonoid.zsmul_neg' n f.val)
private instance bcFintype {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Ring (Bicross k M) :=
  let c (r : k) : Bicross k M := ⟨fun p => if p.2 = 1 then r else 0⟩
  { bcAddCommGroup k M with
    one := c 1, natCast n := c n, intCast n := c n
    mul f g := ⟨fun p => ∑ a, f.val (p.1, a) * g.val (M.lact a⁻¹ p.1, a⁻¹ * p.2)⟩
    left_distrib f g h := bc_ext <| funext fun _ => by
      change ∑ a, f.val _ * (g.val _ + h.val _) = _; simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    right_distrib f g h := bc_ext <| funext fun _ => by
      change ∑ a, (f.val _ + g.val _) * h.val _ = _; simp_rw [add_mul, Finset.sum_add_distrib]; rfl
    zero_mul _ := bc_ext <| funext fun _ => Finset.sum_eq_zero fun _ _ => zero_mul _
    mul_zero _ := bc_ext <| funext fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _
    one_mul _ := bc_ext <| funext fun _ => by
      change ∑ a : A, (if a = 1 then (1 : k) else 0) * _ = _; simp [M.lact_one]
    mul_one _ := bc_ext <| funext fun _ => by
      change ∑ a : A, _ * (if a⁻¹ * _ = 1 then (1 : k) else 0) = _; simp [inv_mul_eq_one]
    mul_assoc _ _ _ := bc_ext <| funext fun _ => by
      change (∑ _, (∑ _, _) * _) = ∑ _, _ * ∑ _, _
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (.mulLeft a⁻¹) _ _ fun _ => by
        simp [← M.lact_mul, mul_assoc]
    natCast_zero := bc_ext <| funext fun _ => by simp only [c, Nat.cast_zero, ite_self]; rfl
    natCast_succ n := bc_ext <| funext fun p => by
      change (c _).val p = (c n).val p + (c 1).val p; dsimp [c]; split_ifs <;> simp
    intCast_ofNat n := bc_ext <| funext fun p => by
      change (c _).val p = (c (n : ℕ)).val p; simp [c]
    intCast_negSucc n := bc_ext <| funext fun p => by
      change (c _).val p = -(c (n + 1 : ℕ)).val p; dsimp [c]; split_ifs <;> simp }
private instance bcModule (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Module k (Bicross k M) where
  smul c f := ⟨c • f.val⟩; one_smul f := bc_ext (one_smul k f.val)
  mul_smul c d f := bc_ext (mul_smul c d f.val); smul_zero c := bc_ext (smul_zero c)
  smul_add c f g := bc_ext (smul_add c f.val g.val); add_smul c d f := bc_ext (add_smul c d f.val)
  zero_smul f := bc_ext (zero_smul k f.val)
private instance bcAlgebra (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Algebra k (Bicross k M) :=
  Algebra.ofModule
    (fun c f g => bc_ext <| funext fun _ => by
      change ∑ a, c * f.val _ * g.val _ = c * ∑ a, _; simp_rw [Finset.mul_sum, mul_assoc])
    (fun c f g => bc_ext <| funext fun _ => by
      change ∑ a, f.val _ * (c * g.val _) = c * ∑ a, _; simp_rw [Finset.mul_sum, mul_left_comm])
private def bcE {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [DecidableEq B] [DecidableEq A]
    (x : B) (a : A) : Bicross k M := ⟨Pi.single (x, a) 1⟩
private lemma bc_val_sum {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] {ι : Type v'} (s : Finset ι) (g : ι → Bicross k M) (p) :
    (∑ i ∈ s, g i).val p = ∑ i ∈ s, (g i).val p :=
  map_sum (AddMonoidHom.mk' (fun q : Bicross k M => q.val p) fun _ _ => rfl) g s
private def bcLin {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A} [CommRing k]
    [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (φ : B → A → W) : Bicross k M →ₗ[k] W where
  toFun f := ∑ x, ∑ a, f.val (x, a) • φ x a
  map_add' f g := by
    change ∑ x, ∑ a, (f.val _ + g.val _) • _ = _; simp only [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, Finset.smul_sum, ← mul_smul]; rfl
private lemma bcLin_bcE {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A}
    [CommRing k] [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] (φ : B → A → W) (x : B) (a : A) :
    bcLin (k := k) (M := M) φ (bcE x a) = φ x a := by
  simp [bcLin, bcE, Pi.single_apply, Prod.ext_iff, ite_and]
private lemma bc_eq_sum {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (f : Bicross k M) : f = ∑ x : B, ∑ a : A, f.val (x, a) • bcE x a :=
  bc_ext <| funext fun p => by
    simp_rw [bc_val_sum]; change f.val p = ∑ x, ∑ a, f.val (x, a) * (bcE x a).val p
    rcases p with ⟨_, _⟩; simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and]
private lemma bcE_mul {k B A} [Group B] [Group A] {M : MatchedPair B A} [CommRing k] [Fintype B]
    [DecidableEq B] [Fintype A] [DecidableEq A] (x y : B) (a b : A) :
    bcE (k := k) (M := M) x a * bcE y b = if x = M.lact a y then bcE x (a * b) else 0 :=
  bc_ext <| funext fun ⟨z, c⟩ => by
    have hl : M.lact a⁻¹ x = y ↔ x = M.lact a y :=
      ⟨fun h => h ▸ (mp_linv M a x).2.symm, fun h => h.symm ▸ (mp_linv M a y).1⟩
    change ∑ d, (bcE x a).val (z, d) * (bcE y b).val (M.lact d⁻¹ z, d⁻¹ * c) = _
    rw [Finset.sum_eq_single a (fun _ _ h => by simp [bcE, Pi.single_apply, Prod.ext_iff, h])
      (by simp)]
    by_cases hz : z = x <;> by_cases h : x = M.lact a y
    · subst z; simp [bcE, Pi.single_apply, Prod.ext_iff, inv_mul_eq_iff_eq_mul, h,
        (mp_linv M a y).1]
    · subst z; simp only [bcE, Pi.single_apply, Prod.ext_iff, inv_mul_eq_iff_eq_mul, mt hl.mp h,
        h, false_and, ↓reduceIte, mul_zero]; rfl
    · simp [bcE, Pi.single_apply, Prod.ext_iff, h, h.symm ▸ hz]
    · simp only [bcE, Pi.single_apply, Prod.ext_iff, hz, h, false_and, ↓reduceIte, zero_mul]; rfl
private def bcAntipode (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Bicross k M →ₗ[k] Bicross k M := bcLin fun y a => bcE (M.lact a⁻¹ y)⁻¹ (mpTw M a y)⁻¹
private lemma bc_lin_ext {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A}
    [CommRing k] [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] {F G : Bicross k M →ₗ[k] W} (h : ∀ x a, F (bcE x a) = G (bcE x a)) :
    F = G := LinearMap.ext fun f => by rw [bc_eq_sum f]; simp only [map_sum, map_smul, h]
private lemma bcAntipode_involutive (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (f : Bicross k M) : bcAntipode k M (bcAntipode k M f) = f :=
  LinearMap.congr_fun (bc_lin_ext (F := bcAntipode k M ∘ₗ bcAntipode k M) (G := .id) fun y a => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bcAntipode, bcLin_bcE, inv_inv,
      (mp_iact M a _).1, (mp_linv M a y).2]
    refine congrArg (bcE y) ?_; dsimp only [mpTw]
    rw [inv_inv, (mp_iact M _ _).2, (mp_linv M _ _).1, ← M.ract_mul, mul_inv_cancel,
      M.ract_one, inv_inv]) f
private instance bcHopfAlgebra (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    HopfAlgebra k (Bicross k M) :=
  let Δ : Bicross k M →ₗ[k] Bicross k M ⊗[k] Bicross k M :=
    bcLin fun z a => ∑ x, bcE x a ⊗ₜ[k] bcE (x⁻¹ * z) (mpTw M a x)
  let ε : Bicross k M →ₗ[k] k :=
    ⟨⟨fun f => ∑ a, f.val (1, a), fun _ _ => Finset.sum_add_distrib⟩,
      fun c f => (Finset.mul_sum Finset.univ (fun a => f.val (1, a)) c).symm⟩
  have hΔ (z a) : Δ (bcE z a) = ∑ x, bcE x a ⊗ₜ[k] bcE (x⁻¹ * z) (mpTw M a x) := bcLin_bcE _ z a
  have hε (z a) : ε (bcE z a) = if z = 1 then 1 else 0 := by
    change ∑ b, (bcE z a).val _ = _; simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and, eq_comm]
  have h1 : (1 : Bicross k M) = ∑ x, bcE x 1 := bc_ext <| funext fun p => by
    rw [bc_val_sum]; change (if p.2 = 1 then _ else _) = _
    simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and]
  have htr (a u v) : mpTw M (mpTw M a u) v = mpTw M a (u * v) := by
    simp only [mpTw, M.compat_left, M.ract_mul, (mp_iact M a u).2]
  { comul := Δ, counit := ε, antipode := bcAntipode k M
    coassoc := bc_lin_ext fun z a => by
      simp only [LinearMap.comp_apply, hΔ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul]
      exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun u _ =>
        Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun _ => by
          simp only [Equiv.coe_mulLeft, htr, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc]
    rTensor_counit_comp_comul := bc_lin_ext fun _ _ => by
      rw [LinearMap.comp_apply, hΔ, map_sum, Finset.sum_eq_single 1
        (fun _ _ h => by simp [hε, h]) (by simp)]; simp [hε, mpTw, M.lact_unit, M.ract_one]
    lTensor_counit_comp_comul := bc_lin_ext fun z _ => by
      rw [LinearMap.comp_apply, hΔ, map_sum, Finset.sum_eq_single z
        (fun _ _ h => by simp [hε, inv_mul_eq_one, h]) (by simp)]; simp [hε]
    counit_one := by change ∑ a : A, (if a = 1 then (1 : k) else 0) = 1; simp
    mul_compr₂_counit := bc_lin_ext fun x a => bc_lin_ext fun y _ => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, bcE_mul, hε]
      by_cases hy : y = 1
      · subst y; rw [M.lact_unit]; by_cases hx : x = 1 <;> simp [hx, hε]
      · by_cases hx : x = M.lact a y
        exacts [by rw [if_pos hx, hε, if_neg hy, mul_zero, if_neg fun h =>
          hy (mp_linj M a ((hx.symm.trans h).trans (M.lact_unit a).symm))], by simp [hx, hy]]
    comul_one := by
      change Δ 1 = (1 : Bicross k M) ⊗ₜ[k] 1; simp_rw [h1, map_sum, TensorProduct.sum_tmul, hΔ,
        mpTw, M.ract_unit, TensorProduct.tmul_sum]
      exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun x _ =>
        Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
    mul_compr₂_comul := bc_lin_ext fun x a => bc_lin_ext fun y b => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        bcE_mul, hΔ, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun u _ => Finset.sum_eq_single (M.lact a⁻¹ u)
        (fun v _ hv => by rw [if_neg fun h : u = _ => hv (h ▸ (mp_linv M a v).1.symm),
          TensorProduct.zero_tmul]) (by simp)]
      have hq (u) : u⁻¹ * x = M.lact (mpTw M a u) ((M.lact a⁻¹ u)⁻¹ * y) ↔ x = M.lact a y := by
        rw [inv_mul_eq_iff_eq_mul]; conv_lhs => arg 2; arg 1; rw [← (mp_linv M a u).2]
        rw [← M.compat_left, mul_inv_cancel_left]
      have ht (u) : mpTw M a u * mpTw M b (M.lact a⁻¹ u) = mpTw M (a * b) u := by
        simp only [mpTw, M.compat_right, mul_inv_rev, M.lact_mul, (mp_linv M b _).2]
      simp_rw [if_pos (mp_linv M a _).2.symm, hq, ht]
      by_cases h : x = M.lact a y <;> simp [h, hΔ]
    mul_antipode_rTensor_comul := bc_lin_ext fun z a => by
      have hc (x) : (M.lact a⁻¹ x)⁻¹ = M.lact (mpTw M a x)⁻¹ (x⁻¹ * z) ↔ z = 1 := by
        rw [← (mp_linj M _).eq_iff, (mp_linv M _ _).2, (mp_iact M a _).1,
          (mp_linv M a x).2, eq_comm, inv_mul_eq_iff_eq_mul, mul_inv_cancel]
      simp only [LinearMap.comp_apply, hΔ, hε, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, bcAntipode, bcLin_bcE, bcE_mul, hc]
      rcases eq_or_ne z 1 with rfl | hz; swap; · simp [hz]
      simp only [↓reduceIte, inv_mul_cancel, Algebra.linearMap_apply, map_one, h1]
      exact Fintype.sum_equiv ⟨fun x => (M.lact a⁻¹ x)⁻¹, fun y => M.lact a y⁻¹,
        fun x => by simp [(mp_linv M a x).2], fun y => by simp [(mp_linv M a _).1]⟩ _ _
        fun _ => rfl
    mul_antipode_lTensor_comul := bc_lin_ext fun z a => by
      have hc (x) : x = M.lact a (M.lact (mpTw M a x)⁻¹ (x⁻¹ * z))⁻¹ ↔ z = 1 := by
        rw [← (mp_linj M a⁻¹).eq_iff, (mp_linv M a _).1, eq_inv_iff_mul_eq_one,
          ← (mp_iact M a x).2, ← M.compat_left, mul_inv_cancel_left]
        conv_lhs => arg 2; rw [← M.lact_unit a⁻¹]
        exact (mp_linj M a⁻¹).eq_iff
      simp only [LinearMap.comp_apply, hΔ, hε, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, bcAntipode, bcLin_bcE, bcE_mul, hc]
      by_cases hz : z = 1 <;> simp [hz, h1, htr, mpTw, M.lact_unit, M.ract_one] }
private def zmodOpt (m : ℕ) : Option (Fin (m + 1)) ≃ ZMod (m + 2) where
  toFun | none => 0 | some i => (i.1 + 1 : ℕ)
  invFun z := if h : z.val = 0 then none else some ⟨z.val - 1, by have := ZMod.val_lt z; omega⟩
  left_inv
    | none => by simp
    | some i => by simp only [ZMod.val_natCast_of_lt (by omega : i.1 + 1 < m + 2),
        Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  right_inv z := by
    by_cases h : z.val = 0
    exacts [by simp [h, ((ZMod.val_eq_zero z).mp h).symm],
      by simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]]
private def zmodStab (m : ℕ) : Equiv.Perm (Fin (m + 1)) →* Equiv.Perm (ZMod (m + 2)) :=
  let e := zmodOpt m
  ⟨⟨fun τ => e.symm.trans ((Equiv.optionCongr τ).trans e), Equiv.ext fun _ => by simp⟩,
   fun _ _ => Equiv.ext fun z => by
     change e _ = e (Equiv.optionCongr _ (e.symm (e _))); rw [e.symm_apply_apply]
     cases e.symm z <;> rfl⟩
private lemma zmodStab_app {m} (τ : Equiv.Perm (Fin (m + 1))) :
    zmodStab m τ 0 = 0 ∧
      ∀ i, zmodStab m τ (zmodOpt m (some i)) = zmodOpt m (some (τ i)) :=
  let h (o) := congrArg (zmodOpt m <| Equiv.optionCongr τ ·)
    ((zmodOpt m).symm_apply_apply o)
  ⟨h none, fun i => h (some i)⟩
private def zmodRot (m : ℕ) : Multiplicative (ZMod (m + 2)) →* Equiv.Perm (ZMod (m + 2)) :=
  ⟨⟨fun x => Equiv.addLeft x.toAdd, Equiv.ext zero_add⟩,
   fun x y => Equiv.ext (add_assoc x.toAdd y.toAdd)⟩
private noncomputable def symFactEquiv (m : ℕ) :
    Equiv.Perm (ZMod (m + 2)) ≃ Multiplicative (ZMod (m + 2)) × Equiv.Perm (Fin (m + 1)) :=
  let e := zmodOpt m
  let dO : Equiv.Perm (Option (Fin (m + 1))) ≃ _ := Equiv.Perm.decomposeOption
  let res (σ : Equiv.Perm (ZMod (m + 2))) := (dO (e.trans (σ.trans e.symm))).2
  have hres (σ : Equiv.Perm (ZMod (m + 2))) (h0 : σ 0 = 0) : zmodStab m (res σ) = σ := by
    let α := e.trans (σ.trans e.symm); have hn : (dO α).1 = none := e.symm_apply_eq.mpr h0
    have h := dO.symm_apply_apply α
    rw [← Prod.eta (dO α), hn, Equiv.Perm.decomposeOption_symm_apply, Equiv.swap_self] at h
    exact Equiv.ext fun z => by
      change e (Equiv.optionCongr (res σ) (e.symm z)) = _; rw [(one_mul _).symm.trans h]; simp [α]
  ⟨fun σ => (.ofAdd (σ 0), res (σ.trans (Equiv.addLeft (-σ 0)))),
   fun p => zmodRot m p.1 * zmodStab m p.2,
   fun σ => Equiv.ext fun z => by
     change σ 0 + zmodStab m _ z = _; rw [hres _ (neg_add_cancel _)]
     exact add_neg_cancel_left (σ 0) (σ z),
   fun ⟨x, τ⟩ => by
     have hx : (zmodRot m x * zmodStab m τ) 0 = x.toAdd := by
       change x.toAdd + zmodStab m τ 0 = _; rw [(zmodStab_app τ).1, add_zero]
     refine Prod.ext (Multiplicative.toAdd.injective hx)
       (Equiv.ext fun i => Option.some.inj <| e.injective ?_)
     rw [← (zmodStab_app _).2, hres _ (neg_add_cancel _)]
     change -(x.toAdd + zmodStab m τ 0) + (x.toAdd + _) = _
     rw [(zmodStab_app τ).1, add_zero, neg_add_cancel_left]; exact (zmodStab_app τ).2 i⟩
private noncomputable def symMatchedPair (m : ℕ) :
    MatchedPair (Multiplicative (ZMod (m + 2))) (Equiv.Perm (Fin (m + 1))) :=
  mpOfFact (zmodRot m) (zmodStab m) (symFactEquiv m) (fun _ => rfl)
private lemma sym_lact_some {m} (τ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    (symMatchedPair m).lact τ (.ofAdd (zmodOpt m (some i))) =
      .ofAdd (zmodOpt m (some (τ i))) :=
  congrArg Multiplicative.ofAdd <| by
    change zmodStab m τ (zmodOpt m (some i) + 0) = _; rw [add_zero, (zmodStab_app τ).2]
private abbrev SymBicross (k : Type u) (m : ℕ) := Bicross k (symMatchedPair m)
private theorem symBicross_not_isCocomm (k : Type u) [CommRing k] [Nontrivial k]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ z : SymBicross k m,
      TensorProduct.comm k (SymBicross k m) (SymBicross k m) (Coalgebra.comul (R := k) z) ≠
        Coalgebra.comul (R := k) z := by
  let e := zmodOpt m; let zS (i) := Multiplicative.ofAdd (e (some i))
  let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let τ := Equiv.swap i0 i1; let x := zS i0; let t := mpTw (symMatchedPair m) τ x
  refine ⟨bcE (x * x) τ, fun heq => ?_⟩
  have hne : t ≠ τ := fun htw => by
    dsimp only [t, x, mpTw] at htw
    rw [Equiv.swap_inv, sym_lact_some, Equiv.swap_apply_left] at htw
    let ia : Fin (m + 1) := ⟨m - 1, by omega⟩; let ib : Fin (m + 1) := ⟨m, by omega⟩
    have hf := Equiv.congr_fun ((symFactEquiv m).symm_apply_apply
      (zmodStab m τ * zmodRot m (zS i1))) (e (some ia))
    change (zmodRot m ((symMatchedPair m).lact τ (zS i1)) *
      zmodStab m ((symMatchedPair m).ract τ (zS i1))) _ =
      zmodStab m τ (e (some i1) + e (some ia)) at hf
    have hz (a b : Fin (m + 1)) (h : a.1 + 1 + (b.1 + 1) = m + 2) : e (some a) + e (some b) = 0 :=
      (Nat.cast_add _ _).symm.trans (h ▸ ZMod.natCast_self _)
    rw [sym_lact_some, Equiv.swap_apply_right, htw] at hf
    change e (some i0) + zmodStab m τ _ = _ at hf
    rw [(zmodStab_app τ).2, hz i1 ia (by dsimp [i1, ia]; omega), (zmodStab_app τ).1,
      ← hz i0 ib (by dsimp [i0, ib]; omega),
      ← Equiv.swap_apply_of_ne_of_ne (a := i0) (b := i1) (x := ib)
        (mt (congrArg Fin.val) (by dsimp [ib, i0]; omega))
        (mt (congrArg Fin.val) (by dsimp [ib, i1]; omega))] at hf
    exact absurd (congrArg Fin.val <| τ.injective <| Option.some.inj <| e.injective <|
      add_left_cancel hf) (by dsimp [ia, ib]; omega)
  let p : SymBicross k m ⊗[k] SymBicross k m →ₗ[k] k := TensorProduct.lift <| LinearMap.mk₂ k
    (fun f g => f.val (x, τ) * g.val (x, t)) (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => mul_assoc _ _ _) (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_left_comm _ _ _)
  have hp := congrArg p heq
  change p (TensorProduct.comm k _ _ (bcLin _ _)) = p (bcLin _ _) at hp
  rw [bcLin_bcE, map_sum, map_sum, map_sum, Finset.sum_eq_zero fun _ _ => by
    simp [p, bcE, Pi.single_apply, hne], Finset.sum_eq_single x (fun _ _ hy => by
    simp [p, bcE, Pi.single_apply, hy.symm]) (by simp)] at hp
  simp [p, bcE, t, inv_mul_cancel_left] at hp
private noncomputable def maSum {k G} [CommRing k] [Fintype G] (u : G → k) : MonoidAlgebra k G :=
  ∑ g, u g • MonoidAlgebra.single g 1
private lemma maSum_repr {k G} [CommRing k] [Fintype G] (u : G → k) (g : G) :
    (MonoidAlgebra.basis G k).repr (maSum u) g = u g := by
  have := Classical.decEq G; let b := MonoidAlgebra.basis G k
  change b.repr (∑ h, u h • b h) g = u g
  simp [map_sum, Finsupp.finsetSum_apply, b.repr_self, Finsupp.single_apply]
private lemma maSum_mul {k G} [CommRing k] [Group G] [Fintype G] (u v : G → k) :
    maSum u * maSum v = maSum fun g => ∑ h, u h * v (h⁻¹ * g) := by
  simp_rw [maSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    MonoidAlgebra.single_mul_single, one_mul, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun h _ => (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => by
    simp [mul_inv_cancel_left]).symm).trans Finset.sum_comm
private def symOrbMk (m : ℕ) (i j : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap i 0 * Equiv.Perm.decomposeFin.symm (0, π) * Equiv.swap j 0
private def symOrbSplit (m : ℕ) (i : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  let dF := Equiv.Perm.decomposeFin (n := m)
  have hc (a b : Fin (m + 1)) (τ) :
      Equiv.swap a 0 * (Equiv.swap a 0 * τ * Equiv.swap b 0) * Equiv.swap b 0 = τ := by
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]; simp [mul_assoc]
  have hpR (τ) (h0 : τ 0 = 0) : dF.symm (0, (dF τ).2) = τ :=
    (congrArg (fun a => dF.symm (a, (dF τ).2))
      (((Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm.trans
        (Equiv.congr_fun (dF.symm_apply_apply τ) 0)).trans h0).symm).trans (dF.symm_apply_apply τ)
  have ha (j π) : symOrbMk m i j π j = i := by
    change Equiv.swap i 0 (dF.symm (0, π) (Equiv.swap j 0 j)) = i; simp [dF]
  have hi (j π) : (symOrbMk m i j π)⁻¹ i = j := Equiv.Perm.inv_eq_iff_eq.mpr (ha j π).symm
  ⟨fun τ => (τ⁻¹ i, (dF (Equiv.swap i 0 * τ * Equiv.swap (τ⁻¹ i) 0)).2),
   fun p => symOrbMk m i p.1 p.2,
   fun τ => by change Equiv.swap i 0 * dF.symm _ * Equiv.swap (τ⁻¹ i) 0 = τ
               rw [hpR _ (by change Equiv.swap i 0 (τ (Equiv.swap (τ⁻¹ i) 0 0)) = 0; simp), hc],
   fun ⟨j, π⟩ => Prod.ext (hi j π) (by
     dsimp only; rw [hi]; exact (congrArg (fun t => (dF t).2) (hc i j _)).trans
       (congrArg Prod.snd (dF.apply_symm_apply (0, π))))⟩
private lemma symOrbProps {m} (i j : Fin (m + 1)) :
    (∀ l π₁ π₂, (symOrbMk m i l π₁)⁻¹ * symOrbMk m i j π₂ = symOrbMk m l j (π₁⁻¹ * π₂)) ∧
    (∀ π, (symOrbMk m i j π)⁻¹ i = j) ∧ (∀ π, symOrbMk m i j π = 1 ↔ i = j ∧ π = 1) := by
  let ι : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) :=
    ⟨⟨fun π => Equiv.Perm.decomposeFin.symm (0, π), Equiv.ext <| Fin.cases (by simp) (by simp)⟩,
     fun _ _ => Equiv.ext <| Fin.cases (by simp) (by simp)⟩
  have h2 (x) (u : Equiv.Perm (Fin (m + 1))) : Equiv.swap x 0 * (Equiv.swap x 0 * u) = u := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hi (π) : (symOrbMk m i j π)⁻¹ i = j := (Prod.mk.inj ((symOrbSplit m i).right_inv (j, π))).1
  refine ⟨fun l π₁ π₂ => ?_, hi, fun π => ⟨fun h => ?_, fun ⟨e1, e2⟩ => by
    subst e1 e2; change _ * ι 1 * _ = 1; simp [ι.map_one]⟩⟩
  · change (_ * ι π₁ * _)⁻¹ * (_ * ι π₂ * _) = _ * ι (π₁⁻¹ * π₂) * _
    simp only [mul_inv_rev, Equiv.swap_inv, ← map_inv, map_mul, mul_assoc, h2]
  · obtain rfl : i = j := by simpa [h] using hi π
    refine ⟨rfl, (Prod.mk.inj <| Equiv.Perm.decomposeFin.symm.injective
      (a₁ := (0, π)) (a₂ := (0, 1)) ?_).2⟩
    have hq := congrArg (fun u => Equiv.swap i 0 * (u * Equiv.swap i 0)) h
    rw [symOrbMk, mul_assoc, mul_assoc, h2, Equiv.swap_mul_self, mul_one, one_mul,
      Equiv.swap_mul_self] at hq; exact hq.trans ι.map_one.symm
private noncomputable def symBicrossOrbitEquiv (k : Type u) [CommRing k] (m : ℕ) :
    SymBicross k m ≃ₐ[k]
      MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
        Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
  let e := zmodOpt m; let zS (i) := Multiplicative.ofAdd (e (some i))
  let rep {G : Type} [Fintype G] := (MonoidAlgebra.basis G k).repr
  have hma {G : Type} [Fintype G] (u v : G → k) : maSum (fun x => u x + v x) = maSum u + maSum v :=
    by simp only [maSum, add_smul, Finset.sum_add_distrib]
  have hm1 {G : Type} [Group G] [Fintype G] [DecidableEq G] (c : k) :
      maSum (fun x : G => c * if x = 1 then 1 else 0) = c • 1 := by
    simp only [maSum, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rfl
  { toFun f := (maSum fun τ => f.val (1, τ),
      fun i j => maSum fun π => f.val (zS i, symOrbMk m i j π))
    invFun p := ⟨fun ⟨x, τ⟩ => match e.symm x.toAdd with
      | none => rep p.1 τ | some i => rep (p.2 i (symOrbSplit m i τ).1) (symOrbSplit m i τ).2⟩
    left_inv f := bc_ext <| funext fun ⟨x, τ⟩ => by
      have hx := e.apply_symm_apply x.toAdd; dsimp only [rep]
      cases h : e.symm x.toAdd <;> rw [h] at hx
      · exact (maSum_repr _ _).trans (by rw [← Multiplicative.toAdd.injective hx]; rfl)
      · dsimp only; rw [maSum_repr, ← Multiplicative.toAdd.injective hx]
        exact congrArg (fun t => f.val (zS _, t)) ((symOrbSplit m _).left_inv τ)
    right_inv := fun ⟨u, N⟩ => Prod.ext
      (rep.injective <| Finsupp.ext fun _ => (maSum_repr _ _).trans <| by
        have h0 : e.symm (Multiplicative.toAdd 1) = none := e.symm_apply_apply none
        dsimp only; rw [h0])
      (funext fun i => funext fun j => rep.injective <| Finsupp.ext fun π =>
        (maSum_repr _ _).trans <| by
          have hi : e.symm (zS i).toAdd = some i := e.symm_apply_apply (some i)
          dsimp only; rw [hi]
          exact congrArg (fun q : _ × _ => rep (N i q.1) q.2) ((symOrbSplit m i).right_inv (j, π)))
    map_add' _ _ := Prod.ext (hma _ _) (funext fun _ => funext fun _ => hma _ _)
    map_mul' f g := Prod.ext
      (by change maSum _ = maSum _ * maSum _; rw [maSum_mul]; exact congrArg maSum (funext fun _ =>
          Finset.sum_congr rfl fun _ _ => by rw [(symMatchedPair m).lact_unit]))
      (funext fun i => funext fun j => rep.injective <| Finsupp.ext fun π => by
        change rep (maSum _) π = rep (∑ _, maSum _ * maSum _) π
        rw [maSum_repr, map_sum, Finsupp.finsetSum_apply,
          Finset.sum_congr rfl fun _ _ => by rw [maSum_mul, maSum_repr]]
        change (∑ τ, f.val _ * g.val (_, τ⁻¹ * _)) = _
        rw [← Equiv.sum_comp (symOrbSplit m i).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π₁ _ => ?_
        change f.val _ * g.val ((symMatchedPair m).lact (symOrbMk m i l π₁)⁻¹ (zS i),
          (symOrbMk m i l π₁)⁻¹ * symOrbMk m i j π) = _
        rw [sym_lact_some, (symOrbProps i l).2.1, (symOrbProps i j).1]; rfl)
    commutes' c := by
      simp_rw [Algebra.algebraMap_eq_smul_one]
      refine Prod.ext (hm1 c) (funext fun i => funext fun j => ?_)
      change maSum (fun π => c * if symOrbMk m i j π = 1 then 1 else 0) = c • (1 : Matrix _ _ _) i j
      simp_rw [(symOrbProps i j).2.2, Matrix.one_apply]
      by_cases h : i = j; exacts [by simp only [h, true_and, ↓reduceIte, hm1], by simp [h, maSum]] }
private def permStdRep (k : Type u) [CommRing k] (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* Matrix (Fin m) (Fin m) k where
  toFun σ i j := (if σ j.castSucc = i.castSucc then 1 else 0) -
    if σ (.last m) = i.castSucc then 1 else 0
  map_one' := Matrix.ext fun i _ => by
    simp [Fin.castSucc_inj, (Fin.castSucc_ne_last i).symm, Matrix.one_apply, eq_comm]
  map_mul' σ _ := Matrix.ext fun i _ => by
    have hs (x : Fin (m + 1)) : (∑ l : Fin m, ((if σ l.castSucc = i.castSucc then (1 : k) else 0) -
        if σ (.last m) = i.castSucc then 1 else 0) * if x = l.castSucc then 1 else 0) =
        (if σ x = i.castSucc then 1 else 0) - if σ (.last m) = i.castSucc then 1 else 0 :=
      Fin.lastCases (by simp [(Fin.castSucc_ne_last _).symm]) (fun _ => by simp) x
    change _ = ∑ l : Fin m, _ * (_ - _); simp_rw [mul_sub, Finset.sum_sub_distrib, hs]; abel
private lemma permStdRep_tr {k : Type u} [CommRing k] {m} (σ : Equiv.Perm (Fin (m + 1))) :
    (permStdRep k m σ).trace =
      ((Finset.univ.filter fun x : Fin (m + 1) => σ x = x).card : k) - 1 := by
  have h1 (p : Fin (m + 1) → Prop) [DecidablePred p] :
      (∑ i : Fin m, if p i.castSucc then (1 : k) else 0) =
        ((Finset.univ.filter p).card : k) - if p (.last m) then 1 else 0 := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]; push_cast; simp
  change (∑ i : Fin m, ((if σ i.castSucc = i.castSucc then (1 : k) else 0) -
    if σ (.last m) = i.castSucc then 1 else 0)) = _
  rw [Finset.sum_sub_distrib, h1 (fun x => σ x = x), h1 (σ (.last m) = ·), Finset.filter_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]; ring
private noncomputable def groupAlgToMM {k : Type u} [Field k] [CharZero k] {G : Type v}
    [Group G] [Fintype G] [DecidableEq G] {r} (d : Fin r → ℕ)
    (ρ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k) (hc : Fintype.card G = ∑ i, d i ^ 2)
    (ho : ∀ g, (∑ i, (d i : k) * (ρ i g).trace) = if g = 1 then (Fintype.card G : k) else 0) :
    MonoidAlgebra k G ≃ₐ[k] MultiMat k d :=
  let Φ : MonoidAlgebra k G →ₐ[k] MultiMat k d := MonoidAlgebra.lift k _ G
    ⟨⟨fun g i => ρ i g, funext fun i => (ρ i).map_one⟩,
     fun _ _ => funext fun i => (ρ i).map_mul _ _⟩
  let b := MonoidAlgebra.basis G k
  have hs (x f g) : b.repr (MonoidAlgebra.single x⁻¹ 1 * f) g = b.repr f (x * g) := by
    have hb (y) : MonoidAlgebra.single x⁻¹ (1 : k) * b y = b (x⁻¹ * y) := by
      simp [b, MonoidAlgebra.single_mul_single]
    conv_lhs => rw [← b.sum_repr f, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    simp_rw [mul_smul_comm, hb, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      inv_mul_eq_iff_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]; simp
  have hi : Function.Injective Φ.toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun f hf => b.repr.injective <| Finsupp.ext fun x => by
      have h0 : (∑ i, (d i : k) * (Φ (MonoidAlgebra.single x⁻¹ 1 * f) i).trace) = 0 := by
        have e : Φ f = 0 := hf; simp [map_mul, e]
      have hΦ (u i) : Φ u i = ∑ g, b.repr u g • ρ i g := by
        conv_lhs => rw [← b.sum_repr u]; simp [b, Φ, Finset.sum_apply]
      simp_rw [hΦ, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hs, Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      simp_rw [mul_left_comm (d _ : k), ← Finset.mul_sum, ho, mul_ite, mul_zero,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _), mul_one] at h0
      simpa using (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  .ofBijective Φ ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_eq_card_basis b, mm_finrank, hc])).mp hi⟩
private def oneDimRep {k G} [CommRing k] [Group G] (χ : G →* k) : G →* Matrix (Fin 1) (Fin 1) k :=
  ⟨⟨fun g _ _ => χ g, Matrix.ext fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j, map_one]; rfl⟩,
   fun _ _ => Matrix.ext fun _ _ => by change χ _ = ∑ _ : Fin 1, _; rw [Fin.sum_univ_one, map_mul]⟩
private lemma oneDimRep_tr {k G} [CommRing k] [Group G] (χ : G →* k) (g) :
    (oneDimRep χ g).trace = χ g := Fin.sum_univ_one _
private def permSgn (k : Type u) [CommRing k] (n : ℕ) : Equiv.Perm (Fin n) →* k :=
  (Int.castRingHom k).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)
private noncomputable def sTrivEquiv (k : Type u) [Field k] [CharZero k] (n : ℕ)
    (hn : n.factorial = 1) [Subsingleton (Equiv.Perm (Fin n))] :
    MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k] MultiMat k ![1] :=
  groupAlgToMM ![1] (Fin.cases (oneDimRep 1) fun i => Fin.elim0 i)
    (by simp [Fintype.card_perm, hn]) fun g => by
      simp [Subsingleton.elim g 1, Fintype.card_perm, hn]
private lemma mset_ge2_le4 {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x) (hs : s.sum ≤ 4) :
    s = 0 ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {2, 2} := by
  induction s using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons a s ih =>
    rw [Multiset.sum_cons] at hs; have := h2 a (Multiset.mem_cons_self a s)
    rcases ih (fun _ h => h2 _ (Multiset.mem_cons_of_mem h)) (by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton, Multiset.sum_zero] at hs
    · rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl <;> simp
    · obtain rfl : a = 2 := by omega
      simp
    all_goals omega
private lemma perm_fix_sum {n} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x => σ x = x).card + σ.cycleType.sum = n := by
  rw [Equiv.Perm.sum_cycleType, (by ext; simp : σ.support = Finset.univ.filter fun x => ¬σ x = x),
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
private noncomputable def s2Equiv (k : Type u) [Field k] [CharZero k] :
    MonoidAlgebra k (Equiv.Perm (Fin 2)) ≃ₐ[k] MultiMat k ![1, 1] :=
  groupAlgToMM ![1, 1] (fun | ⟨0, _⟩ => oneDimRep 1 | ⟨1, _⟩ => oneDimRep (permSgn k 2))
    (by simp [Fintype.card_perm]) fun σ => by
      rw [Fin.sum_univ_two, Fintype.card_perm, Fintype.card_fin]
      change ((1 : ℕ) : k) * (oneDimRep 1 σ).trace + (1 : ℕ) * (oneDimRep (permSgn k 2) σ).trace = _
      simp only [oneDimRep_tr, MonoidHom.one_apply]
      have h := perm_fix_sum σ; rcases mset_ge2_le4 (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
        (by omega : σ.cycleType.sum ≤ 4) with hc | hc | hc | hc | hc
      · rw [Equiv.Perm.cycleType_eq_zero.mp hc]; norm_num [permSgn, Nat.factorial]
      · have hs : σ.sign = -1 := by rw [Equiv.Perm.sign_of_cycleType, hc]; rfl
        rw [if_neg fun e => by simp [e] at hs]; simp [permSgn, hs]
      all_goals simp [hc, Multiset.insert_eq_cons] at h
private lemma perm3_cases (τ : Equiv.Perm (Fin 3)) :
    let c := (Finset.univ.filter fun x => τ x = x).card
    (τ = 1 ∧ τ.sign = 1 ∧ c = 3) ∨ (τ.sign = -1 ∧ c = 1) ∨ (τ ≠ 1 ∧ τ.sign = 1 ∧ c = 0) := by
  have h := perm_fix_sum τ; have hs := Equiv.Perm.sign_of_cycleType τ
  rcases mset_ge2_le4 (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
    (by omega : τ.cycleType.sum ≤ 4) with hc | hc | hc | hc | hc
  · have e := Equiv.Perm.cycleType_eq_zero.mp hc
    exact .inl ⟨e, by simp [e], by rw [hc, Multiset.sum_zero] at h; exact h⟩
  · exact .inr <| .inl ⟨by rwa [hc] at hs, by rw [hc, Multiset.sum_singleton] at h; omega⟩
  · exact .inr <| .inr ⟨fun e => by simp [e] at hc, by rwa [hc] at hs,
      by rw [hc, Multiset.sum_singleton] at h; omega⟩
  all_goals simp [hc, Multiset.insert_eq_cons] at h
private noncomputable def s3Equiv (k : Type u) [Field k] [CharZero k] :
    MonoidAlgebra k (Equiv.Perm (Fin 3)) ≃ₐ[k] MultiMat k ![1, 1, 2] :=
  groupAlgToMM ![1, 1, 2]
    (fun | ⟨0, _⟩ => oneDimRep 1 | ⟨1, _⟩ => oneDimRep (permSgn k 3) | ⟨2, _⟩ => permStdRep k 2)
    (by simp [Fintype.card_perm]; rfl) fun σ => by
      rw [Fin.sum_univ_three, Fintype.card_perm, Fintype.card_fin]
      change ((1 : ℕ) : k) * (oneDimRep 1 σ).trace + (1 : ℕ) * (oneDimRep (permSgn k 3) σ).trace +
        (2 : ℕ) * (permStdRep k 2 σ).trace = _
      simp only [oneDimRep_tr, MonoidHom.one_apply, permStdRep_tr]
      rcases perm3_cases σ with ⟨rfl, hs, hc⟩ | ⟨hs, hc⟩ | ⟨hn, hs, hc⟩
      · rw [if_pos rfl, hc]; simp [permSgn, hs]; norm_num [Nat.factorial]
      · rw [if_neg fun e => by simp [e] at hs, hc]; simp [permSgn, hs]
      · rw [if_neg hn, hc]; simp [permSgn, hs]; norm_num
private def s4V : Fin 3 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨1, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
  | ⟨2, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2
private def s4VIdx (π : Equiv.Perm (Fin 4)) : Fin 3 :=
  if π 0 = 1 then 0 else if π 0 = 2 then 1 else 2
private lemma s4V_conj (σ : Equiv.Perm (Fin 4)) :
    ∀ i, s4V (s4VIdx (σ * s4V i * σ⁻¹)) = σ * s4V i * σ⁻¹ :=
  Equiv.Perm.swap_induction_on σ (fun i => by fin_cases i <;> rfl) fun τ a b hab ih i => by
    have hs (j) : s4V (s4VIdx (Equiv.swap a b * s4V j * (Equiv.swap a b)⁻¹)) =
        Equiv.swap a b * s4V j * (Equiv.swap a b)⁻¹ := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (fin_cases j <;> exact Equiv.ext fun x => by fin_cases x <;> rfl)
    have h := hs (s4VIdx (τ * s4V i * τ⁻¹)); rw [ih i] at h
    simpa only [mul_inv_rev, mul_assoc] using h
private def s4Klein : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) :=
  let f (σ) (i) := s4VIdx (σ * s4V i * σ⁻¹)
  have h1 (i) : f 1 i = i := by fin_cases i <;> rfl
  have hm (σ τ i) : f (σ * τ) i = f σ (f τ i) :=
    have hv : Function.Injective s4V := fun a b h => by
      have e := Equiv.congr_fun h 0; fin_cases a <;> fin_cases b <;> first | rfl | cases e
    hv <| by dsimp only [f]; rw [s4V_conj, s4V_conj, s4V_conj]; simp only [mul_inv_rev, mul_assoc]
  ⟨⟨fun σ => ⟨f σ, f σ⁻¹, fun i => by rw [← hm, inv_mul_cancel, h1],
      fun i => by rw [← hm, mul_inv_cancel, h1]⟩, Equiv.ext h1⟩, fun σ τ => Equiv.ext (hm σ τ)⟩
private lemma s4Klein_sgn (σ : Equiv.Perm (Fin 4)) : (s4Klein σ).sign = σ.sign :=
  Equiv.Perm.swap_induction_on σ rfl fun _ a b hab ih => by
    obtain ⟨i, j, hi, hj⟩ : ∃ i j, s4Klein (Equiv.swap a b) i = i ∧
        s4Klein (Equiv.swap a b) j ≠ j := by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | exact ⟨0, 1, rfl, nofun⟩
        | exact ⟨1, 0, rfl, nofun⟩ | exact ⟨2, 0, rfl, nofun⟩
    rw [map_mul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab]; congr 1
    rcases perm3_cases (s4Klein (Equiv.swap a b)) with ⟨h, _⟩ | ⟨hs, _⟩ | ⟨_, _, c0⟩
    exacts [absurd (Equiv.congr_fun h j) hj, hs,
      absurd hi (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp c0) (Finset.mem_univ i))]
private noncomputable def s4Equiv (k : Type u) [Field k] [CharZero k] :
    MonoidAlgebra k (Equiv.Perm (Fin 4)) ≃ₐ[k] MultiMat k ![1, 1, 2, 3, 3] :=
  let sgnStd : Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) k :=
    ⟨⟨fun σ => permSgn k 4 σ • permStdRep k 3 σ, by simp⟩, fun _ _ => by
      simp [map_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm]⟩
  groupAlgToMM ![1, 1, 2, 3, 3]
    (fun | ⟨0, _⟩ => oneDimRep 1 | ⟨1, _⟩ => oneDimRep (permSgn k 4)
         | ⟨2, _⟩ => (permStdRep k 2).comp s4Klein | ⟨3, _⟩ => permStdRep k 3 | ⟨4, _⟩ => sgnStd)
    (by simp [Fintype.card_perm]; rfl) fun σ => by
      rw [Fin.sum_univ_five, Fintype.card_perm, Fintype.card_fin]
      change ((1 : ℕ) : k) * (oneDimRep 1 σ).trace + (1 : ℕ) * (oneDimRep (permSgn k 4) σ).trace +
        (2 : ℕ) * (permStdRep k 2 (s4Klein σ)).trace + (3 : ℕ) * (permStdRep k 3 σ).trace +
        (3 : ℕ) * (permSgn k 4 σ • permStdRep k 3 σ).trace = _
      simp only [oneDimRep_tr, MonoidHom.one_apply, Matrix.trace_smul, smul_eq_mul, permStdRep_tr]
      have hsum := perm_fix_sum σ; have hsgn := Equiv.Perm.sign_of_cycleType σ
      have hkp := perm3_cases (s4Klein σ); rw [s4Klein_sgn] at hkp
      rcases Int.units_eq_one_or σ.sign with hs | hs
      · rw [(by simp [permSgn, hs] : permSgn k 4 σ = 1)]
        rcases mset_ge2_le4 (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
          (by omega : σ.cycleType.sum ≤ 4) with hc | hc | hc | hc | hc
        · obtain rfl := Equiv.Perm.cycleType_eq_zero.mp hc
          rw [if_pos rfl, s4Klein.map_one]; norm_num [Nat.factorial]
        · rw [hc] at hsgn; exact absurd (hs.symm.trans hsgn) nofun
        · have hf1 : (Finset.univ.filter fun x => σ x = x).card = 1 := by
            rw [hc, Multiset.sum_singleton] at hsum; omega
          rcases hkp with ⟨hk1, _⟩ | ⟨h, _⟩ | ⟨_, _, hk0⟩
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (hf1 ▸ Nat.one_pos)
            have hfx := (Finset.mem_filter.mp hx).2
            have hv (i) : σ (s4V i x) = s4V i x := by
              simpa [Equiv.Perm.mul_apply, σ.symm_apply_eq.mpr hfx.symm] using Equiv.congr_fun
                ((s4V_conj σ i).symm.trans (congrArg s4V (Equiv.congr_fun hk1 i))) x
            have : σ = 1 := Equiv.ext fun y => by fin_cases x <;> fin_cases y <;>
              first | exact hfx | exact hv 0 | exact hv 1 | exact hv 2
            simp [this] at hc
          · exact absurd (hs.symm.trans h) nofun
          · rw [if_neg fun e => by simp [e] at hc, hf1, hk0]; norm_num
        · rw [hc] at hsgn; exact absurd (hs.symm.trans hsgn) nofun
        · have hf0 : (Finset.univ.filter fun x => σ x = x).card = 0 := by
            rw [hc, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
            omega
          have nof {n} {τ : Equiv.Perm (Fin n)}
              (h : (Finset.univ.filter fun x => τ x = x).card = 0) (x) : τ x ≠ x :=
            Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h) (Finset.mem_univ x)
          rcases hkp with ⟨_, _, hk3⟩ | ⟨h, _⟩ | ⟨_, _, hk0⟩
          · rw [if_neg fun e => by simp [e] at hc, hf0, hk3]; norm_num
          · exact absurd (hs.symm.trans h) nofun
          · have h2 : σ.symm 0 = σ 0 := σ.symm_apply_eq.mpr <| (Equiv.congr_fun (by
              rw [← sq, (by simp [← Equiv.Perm.lcm_cycleType, hc, Multiset.insert_eq_cons] :
                2 = orderOf σ), pow_orderOf_eq_one] : σ * σ = 1) 0).symm
            have h0 : s4V (s4VIdx σ) (σ 0) = 0 := by
              have hn := nof hf0 0; dsimp [s4VIdx]; generalize σ 0 = z at hn ⊢
              fin_cases z <;> first | contradiction | rfl
            have e : (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = σ 0 := by
              change σ (s4V _ (σ.symm 0)) = _; rw [h2, h0]
            exact (nof hk0 (s4VIdx σ) <| by
              change (if (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = 1 then 0 else
                if (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = 2 then 1 else 2) = s4VIdx σ; rw [e]; rfl).elim
      · rcases hkp with ⟨_, h, _⟩ | ⟨_, hk1⟩ | ⟨_, h, _⟩ <;>
          first | exact absurd (hs.symm.trans h) nofun | skip
        have hps : permSgn k 4 σ = -1 := by simp [permSgn, hs]
        rw [if_neg fun e : σ = 1 => by simp [e] at hs, hk1, hps]; push_cast; ring
private def matrixToMM {k : Type u} [CommSemiring k] (n : ℕ) {r} (d : Fin r → ℕ) :
    Matrix (Fin n) (Fin n) (MultiMat k d) ≃ₐ[k] MultiMat k (fun i => n * d i) :=
  let sw : Matrix (Fin n) (Fin n) (MultiMat k d) ≃ₐ[k]
      ∀ i, Matrix (Fin n) (Fin n) (Matrix (Fin (d i)) (Fin (d i)) k) :=
    ⟨⟨fun M i p q => M p q i, fun N p q i => N i p q, fun _ => rfl, fun _ => rfl⟩,
     fun _ _ => funext fun _ => Matrix.ext fun _ _ => by
       simp only [Matrix.mul_apply, Finset.sum_apply]; rfl, fun _ _ => rfl,
     fun _ => funext fun _ => Matrix.ext fun p q => by
       by_cases h : p = q <;> simp [Algebra.algebraMap_eq_smul_one, h]⟩
  sw.trans <| AlgEquiv.piCongrRight fun i => (Matrix.compAlgEquiv (Fin n) (Fin (d i)) k k).trans
    (Matrix.reindexAlgEquiv k k finProdFinEquiv)
private def prodToMM {k : Type u} [CommSemiring k] {r₁ r₂}
    (d₁ : Fin r₁ → ℕ) (d₂ : Fin r₂ → ℕ) :
    (MultiMat k d₁ × MultiMat k d₂) ≃ₐ[k] MultiMat k (Sum.elim d₁ d₂ ∘ finSumFinEquiv.symm) :=
  let A (s : Fin r₁ ⊕ Fin r₂) := Matrix (Fin (Sum.elim d₁ d₂ s)) (Fin (Sum.elim d₁ d₂ s)) k
  let e : (MultiMat k d₁ × MultiMat k d₂) ≃ₐ[k] ∀ s, A s :=
    ⟨⟨fun p => Sum.rec p.1 p.2, fun f => (fun i => f (.inl i), fun j => f (.inr j)), fun _ => rfl,
      fun _ => funext fun s => by cases s <;> rfl⟩,
     fun _ _ => funext fun s => by cases s <;> rfl, fun _ _ => funext fun s => by cases s <;> rfl,
     fun _ => funext fun s => by cases s <;> rfl⟩
  e.trans (AlgEquiv.piCongrLeft' k A finSumFinEquiv)
private def mmCongr {k : Type u} [CommSemiring k] {r₁ r₂} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    (e : Fin r₁ ≃ Fin r₂) (hd : ∀ i, d₁ i = d₂ (e i)) : MultiMat k d₁ ≃ₐ[k] MultiMat k d₂ :=
  (AlgEquiv.piCongrRight fun i => Matrix.reindexAlgEquiv k k (finCongr (hd i))).trans
    (AlgEquiv.piCongrLeft k (fun j => Matrix (Fin (d₂ j)) (Fin (d₂ j)) k) e)
private noncomputable def bicrossToMM {k : Type u} [Field k] [CharZero k] (m : ℕ) {r₁ r₂}
    {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ} (d : Fin (r₁ + r₂) → ℕ)
    (e₁ : MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ≃ₐ[k] MultiMat k d₁)
    (e₂ : MonoidAlgebra k (Equiv.Perm (Fin m)) ≃ₐ[k] MultiMat k d₂)
    (hd : ∀ i, (Sum.elim d₁ (fun j => (m + 1) * d₂ j) ∘ finSumFinEquiv.symm) i = d i) :
    SymBicross k m ≃ₐ[k] MultiMat k d :=
  (symBicrossOrbitEquiv k m).trans <| (e₁.prodCongr (e₂.mapMatrix.trans
    (matrixToMM (m + 1) d₂))).trans <| (prodToMM d₁ _).trans
      (mmCongr (.refl _) hd)
private def okada5Dims : Fin 8 → ℕ := ![1, 1, 2, 3, 3, 4, 4, 8]
private noncomputable def symBicross5Wedderburn (k : Type u) [Field k] [CharZero k] :
    SymBicross k 3 ≃ₐ[k] MultiMat k okada5Dims :=
  bicrossToMM 3 okada5Dims (s4Equiv k) (s3Equiv k) fun i => by fin_cases i <;> rfl
private noncomputable def symBicross2EquivGroup (k : Type u) [Field k] [CharZero k] :
    SymBicross k 0 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 2)) :=
  (bicrossToMM 0 ![1, 1] (sTrivEquiv k 1 rfl) (sTrivEquiv k 0 rfl)
    fun i => by fin_cases i <;> rfl).trans (s2Equiv k).symm
private noncomputable def symBicross3EquivGroup (k : Type u) [Field k] [CharZero k] :
    SymBicross k 1 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)) :=
  (bicrossToMM 1 ![1, 1, 2] (s2Equiv k) (sTrivEquiv k 1 rfl)
    fun i => by fin_cases i <;> rfl).trans (s3Equiv k).symm
private noncomputable def symBicross4EquivGroup (k : Type u) [Field k] [CharZero k] :
    SymBicross k 2 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 4)) :=
  (bicrossToMM 2 ![1, 1, 2, 3, 3] (s3Equiv k) (s2Equiv k)
    fun i => by fin_cases i <;> rfl).trans (s4Equiv k).symm
private def blobDims (n : ℕ) (j : Fin (n + 1)) : ℕ := n.choose j.val
private lemma blobDims_pos (n : ℕ) (j : Fin (n + 1)) : 0 < blobDims n j :=
  Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
private def ballotDims (n : ℕ) (j : Fin (n / 2 + 1)) : ℕ :=
  n.choose j.val - if j.val = 0 then 0 else n.choose (j.val - 1)
private lemma choose_lt_succ {n k : ℕ} (h : 2 * (k + 1) ≤ n) : n.choose k < n.choose (k + 1) :=
  lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.choose_pos (by omega))).trans_eq (Nat.choose_succ_right_eq n k).symm) (Nat.zero_le _)
private lemma choose_ge_mid {n a j : ℕ} (ha : a ≤ j) (hja : j + a ≤ n) :
    n.choose a ≤ n.choose j := by
  have hm {b} (h : a ≤ b) : 2 * b ≤ n → n.choose a ≤ n.choose b := by
    induction h with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hb => (ih (by omega)).trans (choose_lt_succ hb).le
  by_cases h2 : 2 * j ≤ n
  exacts [hm ha h2, Nat.choose_symm (by omega : j ≤ n) ▸ hm (by omega) (by omega)]
private lemma ballotDims_pos_nat (n j : ℕ) (h2j : 2 * j ≤ n) :
    0 < n.choose j - if j = 0 then 0 else n.choose (j - 1) := by
  rcases j with _ | _; exacts [by simp, Nat.sub_pos_of_lt (choose_lt_succ h2j)]
private lemma ballotDims_pos (n : ℕ) (j : Fin (n / 2 + 1)) : 0 < ballotDims n j :=
  ballotDims_pos_nat n j.val (by omega)
private lemma fin_sum_take {r k} (hk : k ≤ r) (f : Fin r → ℕ) (hz : ∀ j : Fin r, k ≤ j → f j = 0) :
    ∑ j, f j = ∑ i : Fin k, f ⟨i.1, by omega⟩ :=
  (Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun i : Fin k => ⟨i.1, by omega⟩))
    fun j _ hj => hz j <| not_lt.mp fun h => hj <| Finset.mem_image.mpr
      ⟨⟨j.1, h⟩, Finset.mem_univ _, rfl⟩).symm.trans (Finset.sum_image fun _ _ _ _ h =>
        Fin.ext (Fin.mk.inj h))
private def fRingPerm {r} (σ : Fin r ≃ Fin r) (F : FRing r) : FRing r where
  mul i j l := F.mul (σ i) (σ j) (σ l); one := σ.symm F.one; dual i := σ.symm (F.dual (σ i))
  one_mul _ _ := by simp [F.one_mul, σ.injective.eq_iff]
  mul_one _ _ := by simp [F.mul_one, σ.injective.eq_iff]
  mul_assoc _ _ _ _ := ((σ.sum_comp _).trans (F.mul_assoc _ _ _ _)).trans (σ.sum_comp _).symm
  dual_invol _ := by simp [F.dual_invol]
  dual_left _ _ := by simp [F.dual_left, σ.injective.eq_iff]
  dual_right _ _ := by simp [F.dual_right, σ.injective.eq_iff]
private lemma fRingPerm_dp {r} {d : Fin r → ℕ} {F : FRing r} (σ : Fin r ≃ Fin r)
    (hd : ∀ i, d (σ i) = d i) (hF : FRingDimPres d F) : FRingDimPres d (fRingPerm σ F) :=
  ⟨by dsimp [fRingPerm]; rw [← hd, σ.apply_symm_apply, hF.1],
   fun _ => by dsimp [fRingPerm]; rw [← hd, σ.apply_symm_apply, hF.2.1, hd], fun i j => by
     dsimp [fRingPerm]; rw [← hd i, ← hd j, ← hF.2.2]
     exact (Finset.sum_congr rfl fun l _ => by rw [← hd l]).trans (σ.sum_comp _)⟩
private lemma fRing_at1 {r} (F : FRing r) (a b : Fin r) :
    F.mul a b F.one = if a = F.dual b then 1 else 0 := by
  simpa [F.dual_invol] using F.dual_right a (F.dual b)
private lemma fRing_cyc {r} (F : FRing r) (a b c : Fin r) :
    F.mul a b c = F.mul (F.dual c) a (F.dual b) := by
  simpa [fRing_at1, F.dual_left] using (F.mul_assoc (F.dual c) a b F.one).symm
private lemma fRing_cyc2 {r} (F : FRing r) (a b c : Fin r) :
    F.mul a b c = F.mul b (F.dual c) (F.dual a) := by
  rw [fRing_cyc, fRing_cyc, F.dual_invol]
private lemma fRing_d_one {r} (F : FRing r) : F.dual F.one = F.one := by
  have h := (F.dual_right F.one F.one).symm.trans (F.one_mul _ _)
  rw [if_pos rfl] at h; split_ifs at h with e; exact e.symm
private lemma fRing_sd {r} {d : Fin r → ℕ} {F : FRing r} (hF : FRingDimPres d F) (i : Fin r)
    (hu : ∀ x, d x = d i → x = i) : F.dual i = i := hu _ (hF.2.1 i)
private lemma fRing_eq_zero {r} {d : Fin r → ℕ} {F : FRing r} (hF : FRingDimPres d F)
    (a b j : Fin r) (h : d a * d b < d j) : F.mul a b j = 0 :=
  Classical.not_not.mp fun hn => h.not_ge <| (Nat.le_mul_of_pos_left _
    (Nat.pos_of_ne_zero hn)).trans <| hF.2.2 a b ▸ Finset.single_le_sum
    (f := fun l => F.mul a b l * d l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
private lemma fRing_perm_r {r} {d : Fin r → ℕ} {F : FRing r} (hF : FRingDimPres d F)
    (hd : ∀ i, 0 < d i) {e} (he : d e = 1) (i : Fin r) :
    ∃ j, d j = d i ∧ ∀ l, F.mul i e l = if l = j then 1 else 0 := by
  have hu {f : Fin r → ℕ} {j} (hs : ∑ u, f u * d u = d j) (hj : f j = 1) (l) :
      f l = if l = j then 1 else 0 := by
    split_ifs with h; · exact h ▸ hj
    exact Classical.not_not.mp fun hn => absurd (hs ▸ Finset.add_le_sum (f := fun u => f u * d u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ l) (Ne.symm h))
      (by have := Nat.mul_pos (Nat.pos_of_ne_zero hn) (hd l); rw [hj, one_mul]; omega)
  have hs (a b) (hb : d b = 1) : ∑ l, F.mul a b l * d l = d a := by rw [hF.2.2, hb, mul_one]
  have hle (a b l) (hb : d b = 1) : F.mul a b l * d l ≤ d a := hs a b hb ▸
    Finset.single_le_sum (f := fun u => F.mul a b u * d u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
  have ha := F.mul_assoc i e (F.dual e) i
  simp [hu ((hs e _ ((hF.2.1 e).trans he)).trans (he.trans hF.1.symm))
    ((F.dual_right e e).trans (if_pos rfl)), F.mul_one] at ha
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha.symm ▸ one_ne_zero)
  have := hle i e j he; have := hle j _ i ((hF.2.1 e).trans he); have := hd i; have := hd j
  have := Nat.pos_of_ne_zero (left_ne_zero_of_mul hj)
  have := Nat.pos_of_ne_zero (right_ne_zero_of_mul hj)
  exact ⟨j, by nlinarith, hu ((hs i e he).trans (by nlinarith)) (by nlinarith)⟩
private lemma fRing_one_dim_perm {r : ℕ} {d : Fin r → ℕ} {F : FRing r}
    (hF : FRingDimPres d F) (hd : ∀ i, 0 < d i) {e : Fin r} (he : d e = 1) (i : Fin r) :
    (∃ j : Fin r, d j = d i ∧ ∀ l, F.mul i e l = if l = j then 1 else 0) ∧
    (∃ j : Fin r, d j = d i ∧ ∀ l, F.mul e i l = if l = j then 1 else 0) :=
  ⟨fRing_perm_r hF hd he i, fRing_perm_r (F :=
    { mul a b := F.mul b a, one := F.one, dual := F.dual, one_mul := F.mul_one, mul_one := F.one_mul
      mul_assoc a b c m := by simpa only [mul_comm] using (F.mul_assoc c b a m).symm
      dual_invol := F.dual_invol, dual_left a b := by simpa [eq_comm] using F.dual_right b a
      dual_right a b := by simpa [eq_comm] using F.dual_left b a })
    ⟨hF.1, hF.2.1, fun a b => (hF.2.2 b a).trans (mul_comm _ _)⟩ hd he i⟩
private def blob4Mul (tag : Fin 3) (i j : Fin 5) : Fin 5 → ℕ :=
  if i = 0 then fun l => if l = j then 1 else 0
  else if j = 0 then fun l => if l = i then 1 else 0
  else if i = 4 then fun l => if j = 4 then (if l = 0 then 1 else 0) else (if l = j then 1 else 0)
  else if j = 4 then fun l => if l = i then 1 else 0
  else if i = 2 ∧ j = 2 then ![1, 2, 3, 2, 1]
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![0, 1, 2, 2, 0]
  else if (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then ![0, 2, 2, 1, 0]
  else if i = 1 ∧ j = 1 then
    if tag = 0 then ![1, 2, 1, 0, 1] else if tag = 1 then ![1, 1, 1, 1, 1] else ![0, 1, 2, 0, 0]
  else if i = 3 ∧ j = 3 then
    if tag = 0 then ![1, 1, 1, 1, 1] else if tag = 1 then ![1, 0, 1, 2, 1] else ![0, 0, 2, 1, 0]
  else
    if tag = 0 then ![0, 0, 2, 1, 0] else if tag = 1 then ![0, 1, 2, 0, 0] else ![1, 1, 1, 1, 1]
private def blob4Dual (tag : Fin 3) : Fin 5 → Fin 5 :=
  if tag = 2 then ![0, 3, 2, 1, 4] else id
private lemma blob4Mul_comm (tag : Fin 3) (i j l : Fin 5) :
    blob4Mul tag i j l = blob4Mul tag j i l := by
  fin_cases i <;> fin_cases j <;> rfl
private def blob4FRing (tag : Fin 3) : FRing 5 where
  mul := blob4Mul tag; one := 0; dual := blob4Dual tag
  one_mul i l := by fin_cases i <;> fin_cases l <;> rfl
  mul_one i l := by fin_cases i <;> fin_cases l <;> rfl
  mul_assoc i j k m := by
    let sw (e : Fin 5) : Fin 5 ≃ Fin 5 := if e = 4 then Equiv.swap 0 4 else .refl _
    let L (a c) := ∑ s, blob4Mul tag a j s * blob4Mul tag s c m
    have he {e} (h : e = 0 ∨ e = 4) (a l) : blob4Mul tag e a l = if l = sw e a then 1 else 0 := by
      rcases h with rfl | rfl <;> fin_cases a <;> fin_cases l <;> rfl
    have hsw {e} (h : e = 0 ∨ e = 4) (a b l) :
        blob4Mul tag (sw e a) b l = blob4Mul tag a b (sw e l) := by
      rcases h with rfl | rfl; exacts [rfl, by
        fin_cases tag <;> fin_cases a <;> fin_cases b <;> fin_cases l <;> rfl]
    have hL {e} (h : e = 0 ∨ e = 4) (c) : L e c = L c e := by
      have hi {s} : m = sw e s ↔ s = sw e m :=
        ⟨fun q => q ▸ by rcases h with rfl | rfl <;> simp [sw],
         fun q => q ▸ by rcases h with rfl | rfl <;> simp [sw]⟩
      simp [L, he h, blob4Mul_comm tag _ e, hi, hsw h, blob4Mul_comm tag j c]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ => by
      rw [mul_comm, blob4Mul_comm tag k j, blob4Mul_comm tag t i] : L k i = _)
    have h5 (x : Fin 5) : (x = 0 ∨ x = 4) ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
    rcases h5 i with hi | hi; · exact hL hi k
    rcases h5 k with hk | hk; · exact (hL hk i).symm
    rcases h5 j with hj | hj
    · simp_rw [blob4Mul_comm tag _ j, he hj]; simp [hsw hj, blob4Mul_comm tag i k]
    obtain ⟨c1, c2, c3⟩ : L 1 2 = L 2 1 ∧ L 1 3 = L 3 1 ∧ L 2 3 = L 3 2 := by
      rcases hj with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp [L]; rw [Fin.sum_univ_five]; fin_cases tag <;> fin_cases m <;> rfl)
    rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      first | rfl | exact c1 | exact c2 | exact c3 | exact c1.symm | exact c2.symm | exact c3.symm
  dual_invol i := by fin_cases tag <;> fin_cases i <;> rfl
  dual_left i j := by fin_cases tag <;> fin_cases i <;> fin_cases j <;> rfl
  dual_right i j := by fin_cases tag <;> fin_cases i <;> fin_cases j <;> rfl
private lemma blob4_dims : blobDims 4 = ![1, 4, 6, 4, 1] := funext fun i => by fin_cases i <;> rfl
private lemma blob4_sum {F : FRing 5} (hF : FRingDimPres (blobDims 4) F) (a b : Fin 5) :
    F.mul a b 0 + 4 * F.mul a b 1 + 6 * F.mul a b 2 + 4 * F.mul a b 3 + F.mul a b 4 =
      blobDims 4 a * blobDims 4 b := by
  have h := hF.2.2 a b; rw [blob4_dims, Fin.sum_univ_five] at h; rw [blob4_dims]; dsimp at *; omega
private lemma blob4FRing_dimPres (tag : Fin 3) :
    FRingDimPres (blobDims 4) (blob4FRing tag) := by
  refine ⟨rfl, fun i => by fin_cases tag <;> fin_cases i <;> rfl, fun i j => ?_⟩
  rw [blob4_dims, Fin.sum_univ_five]; fin_cases tag <;> fin_cases i <;> fin_cases j <;> rfl
private lemma blob4_mul13 (F : FRing 5) (h13 : F.dual 1 = 1 ∨ F.dual 1 = 3)
    (h3 : F.dual 3 = if F.dual 1 = 3 then 1 else 3)
    (hab : ∀ {a b}, a = 1 ∨ a = 3 → b = 1 ∨ b = 3 → let e := if a = b then 1 else 0
      F.mul a (F.dual b) 0 = e ∧ F.mul a (F.dual b) 4 = e ∧ F.mul a (F.dual b) 2 = 2 - e ∧
        F.mul a (F.dual b) 1 + F.mul a (F.dual b) 3 = 1 + e)
    {a b} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) (l) :
    F.mul a b l =
      blob4Mul (if F.dual 1 = 3 then 2 else if F.mul 1 1 3 = 0 then 0 else 1) a b l := by
  have g1 := hab (.inl rfl) (.inl rfl); have g2 := hab (.inr rfl) (.inr rfl)
  have g3 := hab (.inl rfl) (.inr rfl); have g4 := hab (.inr rfl) (.inl rfl)
  have e1 := fRing_cyc F 1 3 1; have e2 := fRing_cyc F 3 1 1
  have e3 := fRing_cyc F 3 3 1; have e4 := fRing_cyc F 1 3 3
  have e5 := fRing_cyc F 3 3 3
  have hchk {t} (q : ∀ x, F.mul 1 1 x = blob4Mul t 1 1 x ∧ F.mul 3 3 x = blob4Mul t 3 3 x ∧
      F.mul 1 3 x = blob4Mul t 1 3 x ∧ F.mul 3 1 x = blob4Mul t 3 1 x) :
      F.mul a b l = blob4Mul t a b l := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [q l]
  rcases h13 with h1 | h1 <;> (have h3' := h3; simp only [h1, Fin.reduceEq, ↓reduceIte] at h3' ⊢)
  · simp only [h1, h3', Fin.reduceEq, ↓reduceIte] at g1 g2 g3 g4 e1 e2 e3
    split_ifs <;> exact hchk fun x => by fin_cases x <;> (dsimp [blob4Mul]; omega)
  · simp only [h1, h3', Fin.reduceEq, ↓reduceIte] at g1 g2 g3 g4 e1 e4 e5
    exact hchk fun x => by fin_cases x <;> (dsimp [blob4Mul]; omega)
private lemma blob4_h4f {F : FRing 5} (hF : FRingDimPres (blobDims 4) F) (ho : F.one = 0)
    (hd4 : F.dual 4 = 4) {i} (hi : i = 1 ∨ i = 2 ∨ i = 3) (l) :
    F.mul i 4 l = (if l = i then 1 else 0) ∧ F.mul 4 i l = if l = i then 1 else 0 := by
  obtain ⟨⟨jr, hrd, hr⟩, ⟨jl, hld, hl⟩⟩ :=
    fRing_one_dim_perm hF (blobDims_pos 4) (rfl : blobDims 4 4 = 1) i
  rcases eq_or_ne i 2 with rfl | hi2
  · rw [blob4_dims] at hrd hld; exact ⟨(by fin_cases jr <;> simp_all : jr = 2) ▸ hr l,
      (by fin_cases jl <;> simp_all : jl = 2) ▸ hl l⟩
  have hd : blobDims 4 i = 4 := by rcases hi with rfl | rfl | rfl <;> simp_all [blob4_dims]
  have hok (u v j) (h0 : F.mul u v 0 = 1) (hd' : blobDims 4 u * blobDims 4 v = 16)
      (h4 : F.mul u v 4 = if i = j then 1 else 0) : j = i := Classical.not_not.mp fun hn => by
    have := blob4_sum hF u v; rw [if_neg (Ne.symm hn)] at h4; omega
  exact ⟨hok _ i jr (ho ▸ (F.dual_left i i).trans (if_pos rfl)) (by simp [hF.2.1, hd])
      (by rw [fRing_cyc2, hd4, F.dual_invol, hr]) ▸ hr l,
    hok i _ jl (ho ▸ (F.dual_right i i).trans (if_pos rfl)) (by simp [hF.2.1, hd])
      (by rw [fRing_cyc, hd4, F.dual_invol, hl]) ▸ hl l⟩
private lemma blob4_hab {F : FRing 5} (hF : FRingDimPres (blobDims 4) F) (ho : F.one = 0)
    (hd4 : F.dual 4 = 4) (hd2 : F.dual 2 = 2)
    (h2z : ∀ {a}, a = 1 ∨ a = 3 → F.mul 2 a 0 = 0 ∧ F.mul 2 a 4 = 0)
    {a b} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    let e := if a = b then 1 else 0
    F.mul a (F.dual b) 0 = e ∧ F.mul a (F.dual b) 4 = e ∧ F.mul a (F.dual b) 2 = 2 - e ∧
      F.mul a (F.dual b) 1 + F.mul a (F.dual b) 3 = 1 + e := by
  have h1 {x} (hx : x = 1 ∨ x = 3) (y) : F.mul x (F.dual y) 0 = (if x = y then 1 else 0) ∧
      F.mul x (F.dual y) 4 = if x = y then 1 else 0 := ⟨ho ▸ F.dual_right x y, by
    rw [fRing_cyc, hd4, F.dual_invol,
      (blob4_h4f hF ho hd4 (by rcases hx with rfl | rfl <;> simp) _).2]; simp [eq_comm]⟩
  have h := blob4_sum hF a (F.dual b); obtain ⟨_, _⟩ := h1 ha b; rw [hF.2.1 b, blob4_dims] at h
  have : a ≠ b → F.mul a (F.dual b) 2 ≠ 0 := fun _ h0 => by
    have haa := blob4_sum hF a (F.dual a); obtain ⟨_, _⟩ := h1 ha a
    have h2 := blob4_sum hF 2 a; rw [hF.2.1 a, blob4_dims] at haa; rw [blob4_dims] at h2
    obtain ⟨_, _⟩ := h2z ha
    have : F.mul 2 a a = F.mul a (F.dual a) 2 := by rw [fRing_cyc2, hd2]
    have : F.mul 2 a b = 0 := by rwa [fRing_cyc2, hd2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (dsimp at *; omega)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (dsimp at *; omega)
private lemma blob4_ha22 {F : FRing 5} (hF : FRingDimPres (blobDims 4) F) (ho : F.one = 0)
    (hd4 : F.dual 4 = 4) (hd2 : F.dual 2 = 2)
    (hd13 : ∀ {a}, a = 1 ∨ a = 3 → F.dual a = 1 ∨ F.dual a = 3) :
    (∀ {a}, a = 1 ∨ a = 3 → ∀ l, let v := if a = 1 then ![0, 1, 2, 2, 0] else ![0, 2, 2, 1, 0]
      F.mul a 2 l = v l ∧ F.mul 2 a l = v l) ∧
    (∀ l, F.mul 2 2 l = (![1, 2, 3, 2, 1] : Fin 5 → ℕ) l) ∧
    ∀ {a}, a = 1 ∨ a = 3 → F.mul 2 a 0 = 0 ∧ F.mul 2 a 4 = 0 := by
  have hdi := Function.Involutive.injective F.dual_invol; have h4f := @blob4_h4f F hF ho hd4
  have h2z {a} (ha : a = 1 ∨ a = 3) :
      (F.mul 2 a 0 = 0 ∧ F.mul 2 a 4 = 0) ∧ F.mul a 2 0 = 0 ∧ F.mul a 2 4 = 0 := by
    have hn : a ≠ 2 := by rcases ha with rfl | rfl <;> nofun
    have hd : F.dual a ≠ 2 := hd2 ▸ hdi.ne hn
    refine ⟨⟨?_, by rw [fRing_cyc, hd4, (h4f (by simp) _).2, if_neg hd]⟩, ?_, by rw [fRing_cyc2,
      hd4, (h4f (by simp) _).1, if_neg hd]⟩ <;> simp [← ho, fRing_at1, hd2, hn, hd.symm]
  have hab {a b} := blob4_hab hF ho hd4 hd2 (fun h => (h2z h).1) (a := a) (b := b)
  have ha2 {a} (ha : a = 1 ∨ a = 3) (l) : let v := if a = 1 then ![0, 1, 2, 2, 0] else
      ![0, 2, 2, 1, 0]; F.mul a 2 l = v l ∧ F.mul 2 a l = v l := by
    have hm {y} (hy : y = 1 ∨ y = 3) : F.mul 2 a y = 2 - (if a = y then 1 else 0) ∧
        F.mul a 2 y = 2 - if a = y then 1 else 0 := ⟨by rw [fRing_cyc2, hd2, (hab ha hy).2.2.1], by
      rw [fRing_cyc2, fRing_cyc2 F 2, hd2, (hab (hd13 hy) (hd13 ha)).2.2.1]
      simp [hdi.eq_iff, eq_comm]⟩
    obtain ⟨⟨_, _⟩, _, _⟩ := h2z ha; have h1 := blob4_sum hF a 2; have h2 := blob4_sum hF 2 a
    have := hm (.inl rfl); have := hm (.inr rfl); rw [blob4_dims] at h1 h2
    rcases ha with rfl | rfl <;> fin_cases l <;> (dsimp at *; omega)
  refine ⟨ha2, fun l => ?_, fun h => (h2z h).1⟩
  have : F.mul 2 2 0 = 1 := by simp [← ho, fRing_at1, hd2]
  have : F.mul 2 2 4 = 1 := by rw [fRing_cyc, hd4, hd2, (h4f (by simp) _).2, if_pos rfl]
  have hc {a} (ha : a = 1 ∨ a = 3) : F.mul 2 2 a = 2 := by rw [fRing_cyc, hd2]; rcases hd13 ha with
    e | e <;> [exact e.symm ▸ (ha2 (.inl rfl) 2).1; exact e.symm ▸ (ha2 (.inr rfl) 2).1]
  have := hc (.inl rfl); have := hc (.inr rfl); have h := blob4_sum hF 2 2; rw [blob4_dims] at h
  fin_cases l <;> (dsimp at *; omega)
private theorem blob4_fRing_classify (F : FRing 5) (hF : FRingDimPres (blobDims 4) F)
    (ho : F.one = 0) : ∃ tag : Fin 3, F = blob4FRing tag := by
  have hdi := Function.Involutive.injective F.dual_invol; have hd0 := ho ▸ fRing_d_one F
  have hd4 : F.dual 4 = 4 := by
    have hn := hd0 ▸ hdi.ne (nofun : (4 : Fin 5) ≠ 0); have h := hF.2.1 4; rw [blob4_dims] at h
    generalize F.dual 4 = x at h hn; fin_cases x <;> simp_all
  have hd2 := fRing_sd hF 2 fun x h => by rw [blob4_dims] at h; fin_cases x <;> simp_all
  have hd13 {a} (ha : a = 1 ∨ a = 3) : F.dual a = 1 ∨ F.dual a = 3 := by
    have h := hF.2.1 a; rw [blob4_dims] at h
    rcases ha with rfl | rfl <;> (generalize F.dual _ = x at h; fin_cases x <;> simp_all)
  have h44 (l) : F.mul 4 4 l = if l = 0 then 1 else 0 := by
    obtain ⟨j, _, hj⟩ := (fRing_one_dim_perm hF (blobDims_pos 4) (rfl : blobDims 4 4 = 1) 4).1
    have h0 := (hj 0).symm.trans (by simpa [ho, hd4] using fRing_at1 F 4 4)
    split_ifs at h0 with h; exact h ▸ hj l
  have h4f := @blob4_h4f F hF ho hd4; obtain ⟨ha2, h22, h2z⟩ := blob4_ha22 hF ho hd4 hd2 hd13
  let tag : Fin 3 := if F.dual 1 = 3 then 2 else if F.mul 1 1 3 = 0 then 0 else 1
  have h3 : F.dual 3 = if F.dual 1 = 3 then 1 else 3 := by
    rcases hd13 (.inl rfl) with h1 | h1 <;> simp only [h1, Fin.reduceEq, ↓reduceIte]
    exacts [(hd13 (.inr rfl)).resolve_left fun e => absurd (hdi (e.trans h1.symm)) nofun,
      h1 ▸ F.dual_invol 1]
  have hdu : F.dual = blob4Dual tag := funext fun i => by
    have h3' := h3; dsimp only [tag, blob4Dual]
    rcases hd13 (.inl rfl) with h1 | h1 <;> rw [h1] at h3' ⊢ <;> [split_ifs; skip] <;>
      (dsimp at h3' ⊢; fin_cases i <;> first | assumption | contradiction)
  have h13 {x : Fin 5} : x ≠ 0 → x ≠ 4 → x ≠ 2 → x = 1 ∨ x = 3 := by fin_cases x <;> simp
  have hml : F.mul = blob4Mul tag := funext fun i => funext fun j => funext fun l => by
    rcases eq_or_ne i 0 with rfl | i0; · rw [blob4Mul, if_pos rfl, ← ho, F.one_mul]
    rcases eq_or_ne j 0 with rfl | j0; · rw [blob4Mul, if_neg i0, if_pos rfl, ← ho, F.mul_one]
    rcases eq_or_ne i 4 with rfl | i4
    · rcases eq_or_ne j 4 with rfl | j4; · exact h44 l
      exact (h4f (by fin_cases j <;> simp_all) l).2.trans (by simp_all [blob4Mul])
    rcases eq_or_ne j 4 with rfl | j4
    · exact (h4f (by fin_cases i <;> simp_all) l).1.trans (by simp_all [blob4Mul])
    rcases eq_or_ne i 2 with rfl | i2
    · rcases eq_or_ne j 2 with rfl | j2; · exact h22 l
      exact (ha2 (h13 j0 j4 j2) l).2.trans (by fin_cases j <;> first | rfl | contradiction)
    rcases eq_or_ne j 2 with rfl | j2
    · exact (ha2 (h13 i0 i4 i2) l).1.trans (by fin_cases i <;> first | rfl | contradiction)
    exact blob4_mul13 F (hd13 (.inl rfl)) h3 (blob4_hab hF ho hd4 hd2 h2z) (h13 i0 i4 i2) (h13 j0 j4
      j2) l
  exact ⟨tag, by generalize tag = t at hdu hml ⊢; cases F; dsimp at ho hdu hml; subst_vars; rfl⟩
private theorem blob4_not_hasHopf (k : Type u) [Field k] [CharZero k] :
    ¬ HasHopf k (MultiMat k (blobDims 4)) := fun hH => by
  have h04 (x) (hx : blobDims 4 x = 1) : x = 0 ∨ x = 4 := by
    rw [blob4_dims] at hx; fin_cases x <;> simp_all
  let K := AlgebraicClosure k
  obtain ⟨F, hF, e, hde, _, hh⟩ := mm_middle_assoc_of_hasHopf (K := K) _ (blobDims_pos 4)
    (Finset.card_eq_two.mpr ⟨⟨0, rfl⟩, ⟨4, rfl⟩, nofun,
      Finset.ext fun ⟨i, hi⟩ => by rcases h04 i hi with rfl | rfl <;> simp⟩)
    ((hasHopf_algEquiv_iff (mmBaseChangeEquiv k K _)).mp (hasHopf_baseChange K hH))
  let σ : Fin 5 ≃ Fin 5 := if F.one = 0 then .refl _ else Fin.revPerm
  have hσ (l) : blobDims 4 (σ l) = blobDims 4 l := by dsimp [σ]; split_ifs <;> fin_cases l <;> rfl
  have h4 : σ 4 = e := by
    rcases h04 F.one hF.1 with o | o <;> rcases h04 e hde with r | r <;> simp_all [σ]
  obtain ⟨t, ht⟩ := blob4_fRing_classify _ (fRingPerm_dp σ hσ hF)
    (by change σ.symm F.one = 0; rcases h04 F.one hF.1 with o | o <;> simp [σ, o])
  have hm := congr_fun₃ (congrArg FRing.mul ht); let j : Fin 5 := if t = 2 then 1 else 3
  obtain ⟨c, hc, hcs⟩ := hh (σ 1) (σ j) (h4 ▸ (hm 1 4 1).trans (by fin_cases t <;> rfl))
    (h4 ▸ (hm 4 j j).trans (by fin_cases t <;> rfl))
  have hs : 2 * ∑ l, c (σ l) * blobDims 4 l = 16 := by
    rw [(Finset.sum_congr rfl fun l _ => by rw [← hσ l]).trans (σ.sum_comp fun l => c l * _),
      hcs, hσ, hσ]; fin_cases t <;> rfl
  have hb (l) : c (σ l) ≤ blob4Mul t 1 j l := (hc _).trans_eq (hm 1 j l)
  rw [blob4_dims, Fin.sum_univ_five] at hs
  have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
  fin_cases t <;> (dsimp [j, blob4Mul] at *; omega)
private lemma mmHopfCongr {k : Type u} [Field k] [CharZero k] {n r} {d d' : Fin r → ℕ}
    (w : MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k] MultiMat k d)
    (σ : Fin r ≃ Fin r) (hd : ∀ i, d i = d' (σ i)) : HasHopf k (MultiMat k d') :=
  hasHopf_of_algEquiv_inst (w.trans (mmCongr σ hd)).symm
private lemma blob_hopf_le2 (k : Type u) [Field k] [CharZero k] {n} (hn : n ≤ 2) :
    HasHopf k (MultiMat k (blobDims n)) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact mmHopfCongr (sTrivEquiv k 1 rfl) (.refl _) fun i => by rw [Fin.eq_zero i]; rfl
  · exact mmHopfCongr (s2Equiv k) (.refl _) fun i => by fin_cases i <;> rfl
  · exact mmHopfCongr (s3Equiv k) (Equiv.swap 1 2) fun i => by fin_cases i <;> rfl
private lemma blob_rev {n} (i : Fin (n + 1)) : blobDims n i.rev = blobDims n i := by
  simpa [blobDims, Fin.rev, (by omega : n + 1 - (i.1 + 1) = n - i.1)] using
    Nat.choose_symm (by omega : i.1 ≤ n)
private theorem blob_fRing_iff (n : ℕ) :
    (∃ F : FRing (n + 1), FRingDimPres (blobDims n) F) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by
  refine ⟨fun ⟨F₀, hF₀⟩ => ?_, fun h => ?_⟩
  · by_contra hnot
    have h1d (x : Fin (n + 1)) (hx : blobDims n x = 1) : x.1 = 0 ∨ x.1 = n :=
      Classical.not_not.mp fun h => by
        have := choose_ge_mid (n := n) (by omega : 1 ≤ x.1) (by omega)
        rw [Nat.choose_one_right] at this; dsimp [blobDims] at hx; omega
    let σ : Fin (n + 1) ≃ Fin (n + 1) := if F₀.one.1 = 0 then .refl _ else Fin.revPerm
    have hF := fRingPerm_dp σ
      (fun i => by dsimp [σ]; split_ifs; exacts [rfl, blob_rev i]) hF₀
    let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let ie : Fin (n + 1) := ⟨n, by omega⟩
    have ho : (fRingPerm σ F₀).one = i0 := σ.symm_apply_eq.mpr <| Fin.ext <| by
      dsimp [σ]; split_ifs with h; exacts [h, by simp [Fin.rev, i0, (h1d _ hF₀.1).resolve_left h]]
    generalize fRingPerm σ F₀ = F at hF ho
    have hde : F.dual ie = ie := Fin.ext <|
      (h1d _ ((hF.2.1 ie).trans (Nat.choose_self n))).resolve_left fun h =>
        absurd (congrArg Fin.val <| Function.Involutive.injective F.dual_invol <|
          (Fin.ext h).trans (ho ▸ fRing_d_one F).symm) (by dsimp [ie, i0]; omega)
    set c := F.mul i1 (F.dual i1)
    have hsum : ∑ j, c j * blobDims n j = n ^ 2 := by
      rw [hF.2.2, hF.2.1, blobDims, Nat.choose_one_right, sq]
    have hc0 : c i0 = 1 := by simpa [c, ho] using F.dual_right i1 i1
    have hce : c ie ≤ 1 := by
      obtain ⟨_, _, hj⟩ :=
        (fRing_one_dim_perm hF (blobDims_pos n) (e := ie) (Nat.choose_self n) i1).2
      dsimp [c]; rw [fRing_cyc, hde, F.dual_invol, hj]; split_ifs <;> omega
    by_cases hn9 : 9 ≤ n
    · have hz (j : Fin (n + 1)) (h1 : 3 ≤ j.1) (h2 : j.1 + 3 ≤ n) : c j = 0 :=
        fRing_eq_zero hF _ _ j <| by
          have := choose_ge_mid h1 h2
          have hf := Nat.descFactorial_eq_factorial_mul_choose n 3
          dsimp [Nat.descFactorial, Nat.factorial] at hf; rw [mul_one] at hf
          have : 6 * n < (n - 1) * (n - 2) := by
            zify [(by omega : 1 ≤ n), (by omega : 2 ≤ n)]; nlinarith
          rw [hF.2.1]; dsimp [blobDims]; rw [Nat.choose_one_right]; nlinarith
      have hfold : ∑ i : Fin 3, (c ⟨i.1, by omega⟩ + c (Fin.rev ⟨i.1, by omega⟩)) *
          blobDims n ⟨i.1, by omega⟩ = n ^ 2 := by
        have ht := fin_sum_take (by omega : 3 ≤ n + 1)
          (fun j => if j.1 < 3 then (c j + c j.rev) * blobDims n j else 0)
          fun _ h => if_neg (by omega)
        simp only [Fin.is_lt, ↓reduceIte] at ht; rw [← ht, ← hsum]
        have hr := Equiv.sum_comp Fin.revPerm fun j : Fin (n + 1) =>
          if j.rev.1 < 3 then c j * blobDims n j else 0
        simp only [Fin.revPerm_apply, Fin.rev_rev, blob_rev] at hr
        have hi (p : Prop) [Decidable p] (a b : ℕ) :
            (if p then a + b else 0) = (if p then a else 0) + if p then b else 0 := by
          split_ifs <;> rfl
        simp_rw [add_mul, hi]; rw [Finset.sum_add_distrib, hr, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j.1 < 3 <;> by_cases h2 : j.rev.1 < 3 <;>
          simp only [h1, h2, ↓reduceIte, add_zero, zero_add] <;> dsimp [Fin.rev] at h2
        exacts [by omega, by rw [hz j (by omega) (by omega), zero_mul]]
      rw [Fin.sum_univ_three] at hfold; dsimp [blobDims] at hfold
      have hc0' : c 0 = 1 := hc0; rw [Nat.choose_zero_right, Nat.choose_one_right, hc0',
        (Fin.ext (by simp [Fin.rev, ie]) : Fin.rev (0 : Fin (n + 1)) = ie)] at hfold
      have hc2 : 2 * n.choose 2 = n * (n - 1) := by
        simpa [Nat.descFactorial_succ, mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
      set cb := c ⟨2, by omega⟩ + c (Fin.rev ⟨2, by omega⟩)
      exact absurd (Int.le_of_dvd (by omega) (⟨2 * n - 2 * (c i1 + c i1.rev) - cb * ((n : ℤ) - 1),
        by dsimp only [i1]; zify [(by omega : 1 ≤ n)] at hfold hc2
           linear_combination 2 * hfold - (cb : ℤ) * hc2⟩ : (n : ℤ) ∣ 2 * (1 + c ie))) (by omega)
    · rcases (by omega : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 6) with rfl | rfl | rfl | rfl | rfl
      any_goals
        dsimp only [c, i1, i0, ie] at hsum hc0 hce
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, blobDims, Fin.val_zero,
          Fin.val_succ] at hsum; dsimp [Nat.choose] at hsum
        change F.mul 1 (F.dual 1) 0 = 1 at hc0
        change F.mul 1 (F.dual 1) (.last _) ≤ 1 at hce; dsimp [Fin.last] at hce
      any_goals omega
      have h6 : blobDims 6 = ![1, 6, 15, 20, 15, 6, 1] := funext fun i => by fin_cases i <;> rfl
      have h11 : F.mul 1 (F.dual 1) 6 = 0 ∧ F.mul 1 (F.dual 1) 3 = 1 := by omega
      change F.dual 6 = 6 at hde; change F.one = 0 at ho
      have d3 : F.dual 3 = 3 := fRing_sd hF 3 fun x h => by
        rw [h6] at h; fin_cases x <;> first | rfl | cases h
      have p6 := fRing_one_dim_perm hF (blobDims_pos 6) (rfl : blobDims 6 6 = 1)
      obtain ⟨j1, h1d', hj1⟩ := (p6 1).2; obtain ⟨j3, h3d, hj3⟩ := (p6 3).2
      have h61 : F.mul 6 1 5 = 1 := by
        have h0 : j1 ≠ 1 := fun e => by
          have : F.mul 6 1 1 = 0 := by
            rw [← F.dual_invol 1, ← hde, ← fRing_cyc, F.dual_invol, h11.1]
          simpa [e] using (hj1 1).symm.trans this
        rw [h6] at h1d'; have hj : j1 = 5 := by
          fin_cases j1 <;> first | rfl | exact (h0 (Fin.ext rfl)).elim | exact absurd h1d' nofun
        rw [hj1, hj, if_pos rfl]
      have : F.mul 3 1 5 = 1 := by
        rw [fRing_cyc2, d3]; have hs := hF.2.2 1 (F.dual 5)
        rw [hF.2.1, h6, Fin.sum_univ_seven] at hs
        have : F.mul 1 (F.dual 5) 0 = 0 := by rw [← ho, F.dual_right, if_neg nofun]
        have : F.mul 1 (F.dual 5) 6 = 1 := by rwa [fRing_cyc, hde, F.dual_invol]
        dsimp at hs; have : F.mul 1 (F.dual 5) 3 ≤ 1 := by omega
        omega
      have hs := hF.2.2 3 1; rw [h6, Fin.sum_univ_seven] at hs
      have : F.mul 3 1 0 = 0 := by rw [← ho, ← d3, F.dual_left, if_neg nofun]
      have : F.mul 3 1 6 = 0 := by
        rw [fRing_cyc, hde, hj3, if_neg fun e => by simp [← e, h6, hF.2.1 1] at h3d]
      have : F.mul 3 1 1 = 1 := by rw [fRing_cyc2, d3, h11.2]
      dsimp at hs; have := congrArg (· % 5) hs; omega
  · rcases eq_or_ne n 4 with rfl | _
    exacts [⟨blob4FRing 0, blob4FRing_dimPres 0⟩,
      mm_fRing_of_hasHopf (blobDims_pos n) (blob_hopf_le2 ℚ (by omega))]
private theorem blob_hasHopf_iff (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    HasHopf k (MultiMat k (blobDims n)) ↔ n ≤ 2 :=
  ⟨fun hH => by
    rcases (blob_fRing_iff n).mp (mm_fRing_of_hasHopf (blobDims_pos n) hH) with
      rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact (blob4_not_hasHopf k hH).elim],
   blob_hopf_le2 k⟩
private lemma ballot_step (n j : ℕ) (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    (n + 1).choose j - (n + 1).choose (j - 1) =
      (n.choose j - n.choose (j - 1)) +
        (n.choose (j - 1) - if j - 1 = 0 then 0 else n.choose (j - 2)) := by
  rcases j with _ | _ | t; · omega
  · simp [Nat.choose_succ_succ]; omega
  · have : n.choose (t + 1) < n.choose (t + 2) := choose_lt_succ (by omega)
    have : n.choose t < n.choose (t + 1) := choose_lt_succ (by omega)
    change (n + 1).choose (t + 2) - (n + 1).choose (t + 1) =
      (n.choose (t + 2) - n.choose (t + 1)) + (n.choose (t + 1) - n.choose t)
    have : (n + 1).choose (t + 2) = n.choose (t + 1) + n.choose (t + 2) :=
      Nat.choose_succ_succ n (t + 1)
    have : (n + 1).choose (t + 1) = n.choose t + n.choose (t + 1) := Nat.choose_succ_succ n t
    omega
private lemma ballot_fac (n k : ℕ) (h : 2 * (k + 1) ≤ n) :
    (k + 1).factorial * (n.choose (k + 1) - n.choose k) =
      n.descFactorial k * (n - (2 * k + 1)) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose n k
  rw [Nat.descFactorial_succ, Nat.factorial_succ] at h1; rw [Nat.factorial_succ]
  zify [(choose_lt_succ h).le, (by omega : k ≤ n), (by omega : 2 * k + 1 ≤ n)] at h1 h2 ⊢
  linear_combination -h1 + ((k : ℤ) + 1) * h2
private lemma ballot_ge_ch {n a j : ℕ} (ha : 1 ≤ a) (haj : a ≤ j) (h2j : 2 * j ≤ n) :
    n.choose a ≤ (a + 1) * (n.choose j - n.choose (j - 1)) := by
  have hs {m} (h : a ≤ m) : 2 * m ≤ n → (m + 1) * n.choose a ≤ (a + 1) * n.choose m := by
    induction h with
    | refl => exact fun _ => le_rfl
    | @step m _ ih =>
      intro _; have := ih (by omega); have := Nat.choose_succ_right_eq n m
      have := Nat.mul_le_mul_left (n.choose m) (by omega : m + 2 ≤ n - m); nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := hs haj h2j; have h2 := Nat.choose_succ_right_eq n k
  have h4 := Nat.mul_le_mul_right (n.choose k) (by
    zify [(by omega : k ≤ n), (by omega : 2 * k + 1 ≤ n)]; nlinarith :
    n - k ≤ (k + 2) * (n - (2 * k + 1)))
  have : n.choose (k + 1) ≤ (k + 2) * (n.choose (k + 1) - n.choose k) := by
    zify [(choose_lt_succ h2j).le, (by omega : k ≤ n), (by omega : 2 * k + 1 ≤ n)] at h2 h4 ⊢
    nlinarith
  exact le_of_mul_le_mul_left (a := k + 2) (by rw [Nat.add_sub_cancel]; nlinarith) (by omega)
private lemma ballot_gt_sq {n j : ℕ} (hn : 11 ≤ n) (hj3 : 3 ≤ j) (h2j : 2 * j ≤ n) :
    n * (n - 2) < n.choose j - n.choose (j - 1) := by
  have : 0 < n * (n - 2) := Nat.mul_pos (by omega) (by omega)
  have hzn : (1 ≤ n ∧ 2 ≤ n) ∧ (5 ≤ n ∧ 7 ≤ n) := by omega
  rcases (by omega : j = 3 ∨ j = 4 ∨ 5 ≤ j ∧ 13 ≤ n ∨ n = 11 ∧ j = 5 ∨ n = 12 ∧ (j = 5 ∨ j = 6))
    with rfl | rfl | ⟨h5, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have hf := ballot_fac n 2 h2j; simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have : 6 * (n - 2) < (n - 1) * (n - 5) := by zify [hzn.1.1, hzn.1.2, hzn.2.1]; nlinarith
    nlinarith
  · have hf := ballot_fac n 3 h2j; simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have : 24 < (n - 1) * (n - 7) := by zify [hzn.1.1, hzn.2.2]; nlinarith
    nlinarith
  · have := ballot_ge_ch (by omega : 1 ≤ 5) h5 h2j
    have hf := Nat.descFactorial_eq_factorial_mul_choose n 5
    simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have := Nat.mul_le_mul (by omega : 12 ≤ n - 1)
      (Nat.mul_le_mul (by omega : 10 ≤ n - 3) (by omega : 9 ≤ n - 4)); nlinarith
  all_goals dsimp [Nat.choose]; omega
private lemma ballot_gt_cube {m j : ℕ} (hm : 10 ≤ m) (hj4 : 4 ≤ j) (hjm : j ≤ m) :
    m * (2 * m - 1) * (2 * m - 3) < (2 * m).choose j - (2 * m).choose (j - 1) := by
  have : 0 < m * (2 * m - 1) * (2 * m - 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hz : (2 ≤ 2 * m ∧ 3 ≤ 2 * m) ∧ (7 ≤ 2 * m ∧ 9 ≤ 2 * m) := by omega
  rcases (by omega : j = 4 ∨ j = 5 ∨ 6 ≤ j) with rfl | rfl | h6
  · have hf := ballot_fac (2 * m) 3 (by omega)
    simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have : 12 * (2 * m - 3) < (2 * m - 2) * (2 * m - 7) := by zify [hz.1, hz.2.1]; nlinarith
    nlinarith
  · have hf := ballot_fac (2 * m) 4 (by omega)
    simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have : 60 < (2 * m - 2) * (2 * m - 9) := by zify [hz.1.1, hz.2.2]; nlinarith
    nlinarith
  · have := ballot_ge_ch (n := 2 * m) (by omega : 1 ≤ 6) h6 (by omega)
    have hf := Nat.descFactorial_eq_factorial_mul_choose (2 * m) 6
    simp only [Nat.factorial, Nat.descFactorial, Nat.sub_zero] at hf
    have := Nat.mul_le_mul (by omega : 18 ≤ 2 * m - 2)
      (Nat.mul_le_mul (by omega : 16 ≤ 2 * m - 4) (by omega : 15 ≤ 2 * m - 5)); nlinarith
private lemma tl_hopf_le2 (k : Type u) [Field k] [CharZero k] {n} (hn : n ≤ 2) :
    HasHopf k (MultiMat k (ballotDims n)) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> first
    | exact mmHopfCongr (sTrivEquiv k 1 rfl) (.refl _) fun i => by rw [Fin.eq_zero i]; rfl
    | exact mmHopfCongr (s2Equiv k) (.refl _) fun i => by fin_cases i <;> rfl
private lemma tl_no_10 (F : FRing 6) (hF : FRingDimPres (ballotDims 10) F) (ho : F.one = 0) :
    False := by
  have hd : ballotDims 10 = ![1, 9, 35, 75, 90, 42] := funext fun i => by fin_cases i <;> rfl
  have sd (i) (h : i = 1 ∨ i = 2 ∨ i = 5) : F.dual i = i := fRing_sd hF i fun x hx => by
    rw [hd] at hx; rcases h with rfl | rfl | rfl <;> (fin_cases x <;> simp_all)
  have d1 := sd 1 (by simp); have d2 := sd 2 (by simp); have d5 := sd 5 (by simp)
  have h1 : F.mul 1 1 2 = 1 ∧ F.mul 1 1 5 = 0 := by
    have h := hF.2.2 1 1; rw [hd, Fin.sum_univ_six] at h; dsimp at h
    have : F.mul 1 1 0 = 1 := by simpa [ho, d1] using fRing_at1 F 1 1
    have : F.mul 1 1 2 = 1 := by have := congrArg (· % 3) h; omega
    have : F.mul 1 1 5 ≤ 1 := by omega
    omega
  have hb : F.mul 2 1 5 = 3 := by
    have h := hF.2.2 2 1; rw [hd, Fin.sum_univ_six] at h; dsimp at h
    have : F.mul 2 1 0 = 0 := by simp [← ho, fRing_at1, d1]
    have : F.mul 2 1 1 = 1 := by rw [fRing_cyc2, d1, d2, h1.1]
    have := congrArg (· % 5) h; omega
  have h := hF.2.2 1 5; rw [hd, Fin.sum_univ_six] at h; dsimp at h
  have : F.mul 1 5 0 = 0 := by simp [← ho, fRing_at1, d5]
  have : F.mul 1 5 1 = 0 := by rw [← h1.2, fRing_cyc2 F 1 1 5, d5, d1]
  have : F.mul 1 5 2 = 3 := by rw [← hb, fRing_cyc2 F 2 1 5, d5, d2]
  have : F.mul 1 5 5 = 4 := by have := congrArg (· % 5) h; omega
  omega
private lemma tl_no_small {n} (hn3 : 3 ≤ n) (hn10 : n ≤ 10)
    (F : FRing (n / 2 + 1)) (hF : FRingDimPres (ballotDims n) F) (ho : F.one = ⟨0, by omega⟩) :
    False := by
  have h11 := hF.2.2 ⟨1, by omega⟩ (F.dual ⟨1, by omega⟩); rw [hF.2.1] at h11
  have h10 : F.mul ⟨1, by omega⟩ (F.dual ⟨1, by omega⟩) ⟨0, by omega⟩ = 1 :=
    ho ▸ (F.dual_right _ _).trans (if_pos rfl)
  have h21 {h4 : 4 ≤ n}
      (d1 : F.dual ⟨1, by omega⟩ = ⟨1, by omega⟩) (d2 : F.dual ⟨2, by omega⟩ = ⟨2, by omega⟩) :
      let a : Fin (n / 2 + 1) := ⟨1, by omega⟩; let b : Fin (n / 2 + 1) := ⟨2, by omega⟩
      F.mul b a ⟨0, by omega⟩ = 0 ∧ F.mul b a a = F.mul a a b ∧
        ∑ j, F.mul b a j * ballotDims n j = ballotDims n b * ballotDims n a :=
    ⟨by rw [← ho, fRing_at1, d1, if_neg (by simp [Fin.ext_iff])],
     by rw [fRing_cyc2, d1, d2], hF.2.2 _ _⟩
  rcases (by omega : n = 3 ∨ n = 7 ∨ n = 9 ∨ n = 6 ∨ n = 10 ∨ n = 4 ∨ n = 5 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ballotDims, Fin.val_zero,
      Fin.val_succ] at h11; dsimp [Nat.choose] at h11; change F.mul 1 (F.dual 1) 0 = 1 at h10
  · omega
  · omega
  · omega
  · have hd : ballotDims 6 = ![1, 5, 9, 5] := funext fun i => by fin_cases i <;> rfl
    have d2 := fRing_sd hF 2 fun x h => by rw [hd] at h; fin_cases x <;> simp_all
    set u := F.dual 1; have ho' : F.one = 0 := ho
    have : F.mul 2 u 0 = 0 := by rw [← ho', F.dual_right, if_neg nofun]
    have hle {j} (hj : j = 1 ∨ j = 3) : F.mul 2 u j ≤ 2 := by
      have : F.mul u (F.dual j) 2 = F.mul 2 u j := by rw [fRing_cyc, d2, F.dual_invol]
      have h := hF.2.2 u (F.dual j); rw [hF.2.1 1, hF.2.1 j, hd, Fin.sum_univ_four] at h
      rcases hj with rfl | rfl <;> (dsimp at h; omega)
    have : F.mul 2 u u = 1 := by
      rw [← d2, ← fRing_cyc F u 1 2]; have h := hF.2.2 u 1
      have : F.mul u 1 0 = 1 := ho' ▸ (F.dual_left 1 1).trans (if_pos rfl)
      rw [hF.2.1 1, hd, Fin.sum_univ_four] at h; dsimp at h; omega
    have : 1 ≤ F.mul 2 u 1 + F.mul 2 u 3 := by
      have h := hF.2.1 1; rw [hd] at h; change ![1, 5, 9, 5] u = _ at h
      generalize u = x at *; fin_cases x <;> (dsimp at *; omega)
    have hs := hF.2.2 2 u; rw [hF.2.1 1, hd, Fin.sum_univ_four] at hs
    have := hle (.inl rfl); have := hle (.inr rfl); dsimp at hs; omega
  · exact tl_no_10 F hF ho
  all_goals
    have d1 : F.dual 1 = 1 := fRing_sd hF 1 fun x h => by
      fin_cases x <;> first | rfl | exact absurd h nofun
    have d2 : F.dual 2 = 2 := fRing_sd hF 2 fun x h => by
      fin_cases x <;> first | rfl | exact absurd h nofun
    obtain ⟨z0, z1, hs⟩ := h21 (h4 := by omega) d1 d2; rw [d1] at h11 h10
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ballotDims, Fin.val_zero,
      Fin.val_succ] at hs; dsimp [Nat.choose] at hs z0 z1
    have := congrArg (· % 2) hs; omega
private lemma tl_no_12 (F : FRing 7) (hF : FRingDimPres (ballotDims 12) F) (ho : F.one = 0)
    (hs0 : F.mul 2 1 0 = 0) (hs1 : F.mul 2 1 1 = 1) : False := by
  have hd : ballotDims 12 = ![1, 11, 54, 154, 275, 297, 132] :=
    funext fun i => by fin_cases i <;> rfl
  have sd (j) := fRing_sd hF j fun x h => by rw [hd] at h; fin_cases j <;> fin_cases x <;> simp_all
  have hs := hF.2.2 2 1; rw [hd, Fin.sum_univ_seven] at hs; dsimp at hs
  have hz (j : Fin 7) (hj : 3 ≤ j.1) : F.mul 2 1 j = 0 := by
    have : F.mul 2 1 j = F.mul 1 j 2 := by rw [fRing_cyc2, sd, sd]
    have h := hF.2.2 1 j; rw [hd, Fin.sum_univ_seven] at h
    have : F.mul 1 j 0 = 0 := by
      rw [← ho, fRing_at1, sd, if_neg (Fin.ne_of_val_ne (by omega))]
    rcases (by fin_cases j <;> simp_all : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl
      <;> (dsimp at h; have := congrArg (· % 11) h; omega)
  rw [hz 3 (by omega), hz 4 (by omega), hz 5 (by omega), hz 6 (by omega)] at hs; omega
private theorem tl_fRing_iff (n : ℕ) :
    (∃ F : FRing (n / 2 + 1), FRingDimPres (ballotDims n) F) ↔ n ≤ 2 := by
  refine ⟨fun ⟨F, hF⟩ => ?_, fun h => mm_fRing_of_hasHopf (ballotDims_pos n) (tl_hopf_le2 ℚ h)⟩
  by_contra hgt; let i0 : Fin (n / 2 + 1) := ⟨0, by omega⟩
  have ho : F.one = i0 := Classical.not_not.mp fun h => by
    have hv : F.one.1 ≠ 0 := fun e => h (Fin.ext e); have h1 := hF.1; dsimp [ballotDims] at h1
    rw [if_neg hv] at h1; rcases eq_or_ne F.one.1 1 with e | e
    · rw [e, Nat.choose_one_right, Nat.choose_zero_right] at h1; omega
    · have hc := ballot_ge_ch (n := n) (by omega : 1 ≤ 2) (by omega : 2 ≤ F.one.1) (by omega)
      have hf := Nat.descFactorial_eq_factorial_mul_choose n 2
      simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hf
      have := Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : 3 ≤ n - 1); rw [h1] at hc; nlinarith
  rcases lt_or_ge n 11 with _ | hn; · exact tl_no_small (by omega) (by omega) F hF ho
  let i1 : Fin (n / 2 + 1) := ⟨1, by omega⟩; let i2 : Fin (n / 2 + 1) := ⟨2, by omega⟩
  have hd0 : ballotDims n i0 = 1 := by simp [ballotDims, i0]
  have hd1 : ballotDims n i1 = n - 1 := by simp [ballotDims, i1]
  have hb2 : 2 * ballotDims n i2 = n * (n - 3) := by
    simpa [ballotDims, i2, Nat.factorial, Nat.descFactorial] using ballot_fac n 1 (by omega)
  have hlow (j : Fin (n / 2 + 1)) (h : ballotDims n j ≤ n * (n - 2)) :
      j = i0 ∨ j = i1 ∨ j = i2 := by
    rcases lt_or_ge j.1 3 with _ | hj
    · rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with e | e | e <;>
        simp [Fin.ext_iff, i0, i1, i2, e]
    · have := ballot_gt_sq hn hj (by omega); rw [ballotDims, if_neg (by omega)] at h; omega
  have : 2 * (n - 1) < n * (n - 3) := by zify [(by omega : 1 ≤ n), (by omega : 3 ≤ n)]; nlinarith
  have d1 : F.dual i1 = i1 := by
    have hm := (hF.2.1 i1).trans hd1; have : n ≤ n * (n - 2) := Nat.le_mul_of_pos_right n (by omega)
    rcases hlow _ (hm.trans_le (by omega)) with h | h | h <;>
      [rw [h, hd0] at hm; exact h; rw [h] at hm] <;> omega
  have h11 : ∑ j, F.mul i1 i1 j * ballotDims n j = (n - 1) ^ 2 := by rw [hF.2.2, hd1, sq]
  have h10 : F.mul i1 i1 i0 = 1 := by simpa [ho, d1] using fRing_at1 F i1 i1
  rw [fin_sum_take (by omega : 3 ≤ n / 2 + 1) _ fun j hj => Classical.not_not.mp fun ne => by
    have hle := h11 ▸ Finset.add_le_sum (f := fun l => F.mul i1 i1 l * ballotDims n l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0) (Finset.mem_univ j)
      (Fin.ne_of_val_ne (by dsimp [i0]; omega))
    have := Nat.le_mul_of_pos_left (ballotDims n j) (Nat.pos_of_ne_zero (left_ne_zero_of_mul ne))
    have : (n - 1) ^ 2 = n * (n - 2) + 1 := by zify [(by omega : 1 ≤ n), (by omega : 2 ≤ n)]; ring
    rcases hlow j (by rw [h10, hd0] at hle; omega) with rfl | rfl | rfl <;>
      simp [i0, i1, i2] at hj, Fin.sum_univ_three] at h11
  change F.mul i1 i1 i0 * ballotDims n i0 + F.mul i1 i1 i1 * ballotDims n i1 +
    F.mul i1 i1 i2 * ballotDims n i2 = _ at h11
  rw [h10, hd0, hd1, one_mul] at h11
  obtain ⟨hc2, m, rfl⟩ : F.mul i1 i1 i2 = 1 ∧ 2 ∣ n := by
    set a1 := F.mul i1 i1 i1; set a2 := F.mul i1 i1 i2
    have hmod : ((n : ℤ) - 1) * (2 * (n - 1) - 2 * a1 - a2 * (n - 2)) = 2 * (1 - a2) := by
      zify [(by omega : 1 ≤ n), (by omega : 3 ≤ n)] at h11 hb2
      linear_combination -2 * h11 + (a2 : ℤ) * hb2
    have ha2 : a2 = 1 := by
      have : 2 * (n - 1) ^ 2 < 3 * (n * (n - 3)) := by
        zify [(by omega : 1 ≤ n), (by omega : 3 ≤ n)]; nlinarith
      have : a2 ≤ 2 := Classical.not_not.mp fun _ => by
        have := Nat.mul_le_mul_right (2 * ballotDims n i2) (by omega : 3 ≤ a2); nlinarith
      have hd (k : ℤ) (hk : ((n : ℤ) - 1) * k = 2) : False :=
        absurd (Int.le_of_dvd (by omega) (⟨k, hk.symm⟩ : ((n : ℤ) - 1) ∣ 2)) (by omega)
      rcases (by omega : a2 = 0 ∨ a2 = 1 ∨ a2 = 2) with h | h | h <;> [skip; exact h; skip] <;>
        rw [h] at hmod <;> push_cast at hmod
      exacts [(hd (2 * (n - 1) - 2 * a1) (by linear_combination hmod)).elim,
        (hd (2 * a1 + 2 * (n - 2) - 2 * (n - 1)) (by linear_combination -hmod)).elim]
    exact ⟨ha2, a1, by rw [ha2] at hmod; zify at hmod ⊢; nlinarith only [hmod, hn]⟩
  have hd2 : ballotDims (2 * m) i2 = m * (2 * m - 3) := by linarith
  have d2 : F.dual i2 = i2 := by
    have hm := (hF.2.1 i2).trans hd2
    rcases hlow _ (hm.trans_le (Nat.mul_le_mul (by omega) (by omega))) with h | h | h <;>
      [rw [h, hd0] at hm; rw [h, hd1] at hm; exact h] <;> omega
  have hs := hF.2.2 i2 i1; rw [hd2, hd1] at hs
  have hs0 : F.mul i2 i1 i0 = 0 := by simp [← ho, fRing_at1, d1, Fin.ext_iff, i1, i2]
  have hs1 : F.mul i2 i1 i1 = 1 := by rwa [fRing_cyc2, d1, d2]
  by_cases hm10 : 10 ≤ m
  · let b := ballotDims (2 * m); let i3 : Fin (2 * m / 2 + 1) := ⟨3, by omega⟩
    rw [fin_sum_take (by omega : 4 ≤ 2 * m / 2 + 1) _ fun j hj => by
      rw [fRing_eq_zero hF i2 i1 j (by
        rw [hd2, hd1, mul_right_comm, ballotDims, if_neg (by omega)]
        exact ballot_gt_cube hm10 hj (by omega)), zero_mul], Fin.sum_univ_four] at hs
    change F.mul i2 i1 i0 * b i0 + F.mul i2 i1 i1 * b i1 + F.mul i2 i1 i2 * b i2 +
      F.mul i2 i1 i3 * b i3 = _ at hs
    rw [hs0, zero_mul, zero_add, hs1, one_mul] at hs; dsimp only [b] at hs; rw [hd1, hd2] at hs
    set b2 := F.mul i2 i1 i2; set b3 := F.mul i2 i1 i3
    have hf := ballot_fac (2 * m) 2 (by omega)
    dsimp [Nat.factorial, Nat.descFactorial] at hf; rw [mul_one] at hf
    change 6 * b i3 = _ at hf
    exact absurd (Int.le_of_dvd (by omega) (⟨6 + 3 * b2 * (2 * m - 3) +
      b3 * (2 * m - 1) * (2 * m - 5) - 3 * (2 * m - 3) * (2 * m - 1), by
        zify [(by omega : 1 ≤ 2 * m), (by omega : 3 ≤ 2 * m), (by omega : 5 ≤ 2 * m)] at hs hf
        nlinarith only [hs, hf]⟩ : (m : ℤ) ∣ 3)) (by omega)
  · have hbd (j : Fin (2 * m / 2 + 1)) : ballotDims (2 * m) j = if j.1 = 0 then 1 else
        (2 * m).descFactorial (j.1 - 1) * (2 * m - (2 * (j.1 - 1) + 1)) / j.1.factorial := by
      split_ifs with h; · simp [ballotDims, h]
      rw [ballotDims, if_neg h]; refine (Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _) ?_).symm
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.1), mul_comm] using
        (ballot_fac (2 * m) (j.1 - 1) (by omega)).symm
    rcases (by omega : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 6) with rfl | rfl | rfl | rfl
    any_goals
      change F.mul 2 1 0 = 0 at hs0; change F.mul 2 1 1 = 1 at hs1
      change ∑ j, F.mul 2 1 j * _ = _ at hs; simp_rw [hbd] at hs
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
        Fin.isValue] at hs; norm_num [Nat.descFactorial_succ, Nat.factorial] at hs
      rw [(hs0 : F.mul 2 1 0 = 0), (hs1 : F.mul 2 1 1 = 1)] at hs
    exacts [by have := congrArg (· % 7) hs; omega, by have := congrArg (· % 2) hs; omega,
      by have := congrArg (· % 3) hs; omega, tl_no_12 F hF ho hs0 hs1]
private theorem tl_hasHopf_iff (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    HasHopf k (MultiMat k (ballotDims n)) ↔ n ≤ 2 :=
  ⟨fun hH => (tl_fRing_iff n).mp (mm_fRing_of_hasHopf (ballotDims_pos n) hH), tl_hopf_le2 k⟩

private def commSubalg {k : Type u} {W : Type v} {ι : Sort w} [CommRing k]
    [AddCommGroup W] [Module k W] (α : ι → Module.End k W) :
    Subalgebra k (Module.End k W) where
  carrier := {f | ∀ s : ι, f ∘ₗ α s = α s ∘ₗ f}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb s := LinearMap.ext fun x =>
    (congrArg a (LinearMap.congr_fun (hb s) x)).trans (LinearMap.congr_fun (ha s) (b x))
  zero_mem' s := LinearMap.ext fun _ => (map_zero (α s)).symm
  add_mem' {a b} ha hb s := LinearMap.ext fun x =>
    (congrArg₂ (· + ·) (LinearMap.congr_fun (ha s) x) (LinearMap.congr_fun (hb s) x)).trans
      (map_add (α s) (a x) (b x)).symm
  algebraMap_mem' c s := LinearMap.ext fun x => (map_smul (α s) c x).symm

private def commSubalgCongr {k : Type u} {W₁ : Type v} {W₂ : Type v'} {ι₁ : Sort w} {ι₂ : Sort w'}
    [CommRing k] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {α₁ : ι₁ → Module.End k W₁} {α₂ : ι₂ → Module.End k W₂} (e : W₁ ≃ₗ[k] W₂)
    (h12 : ∀ s₂, ∃ s₁, ∀ x, e (α₁ s₁ x) = α₂ s₂ (e x))
    (h21 : ∀ s₁, ∃ s₂, ∀ x, e (α₁ s₁ x) = α₂ s₂ (e x)) :
    commSubalg α₁ ≃ₐ[k] commSubalg α₂ where
  toFun f := ⟨e.toLinearMap ∘ₗ f.1 ∘ₗ e.symm.toLinearMap, fun s₂ => LinearMap.ext fun y => by
    obtain ⟨s₁, hs⟩ := h12 s₂
    have hy : e.symm (α₂ s₂ y) = α₁ s₁ (e.symm y) := e.injective (by simp [hs])
    simpa [hy] using (congrArg e (LinearMap.congr_fun (f.2 s₁) (e.symm y))).trans (hs _)⟩
  invFun f := ⟨e.symm.toLinearMap ∘ₗ f.1 ∘ₗ e.toLinearMap, fun s₁ => LinearMap.ext fun x => by
    obtain ⟨s₂, hs⟩ := h21 s₁
    exact e.injective (by simpa [hs] using LinearMap.congr_fun (f.2 s₂) (e x))⟩
  left_inv _ := Subtype.ext (by ext; simp); right_inv _ := Subtype.ext (by ext; simp)
  map_add' _ _ := Subtype.ext (by ext; simp); map_mul' _ _ := Subtype.ext (by ext; simp)
  commutes' _ := Subtype.ext (by ext; simp [Algebra.algebraMap_eq_smul_one])

private lemma sum_single_univ {α : Type v} {M : Type u} [Fintype α] [AddCommMonoid M]
    (a : α) {f : α → M} (h : ∀ b, b ≠ a → f b = 0) : ∑ b, f b = f a :=
  Finset.sum_eq_single a (fun b _ => h b) fun ha => absurd (Finset.mem_univ a) ha

private lemma fun_eq_sum_single {k : Type u} {α : Type v} [Semiring k] [Fintype α] [DecidableEq α]
    (f : α → k) : f = ∑ a, f a • Pi.single a (1 : k) := funext fun _ => by simp [Pi.single_apply]

private lemma lin_eq_zero_of_single {k : Type u} {α : Type v} {W : Type w} [Semiring k]
    [Finite α] [DecidableEq α] [AddCommMonoid W] [Module k W] {T : (α → k) →ₗ[k] W}
    (h : ∀ a, T (Pi.single a 1) = 0) : T = 0 := by
  cases nonempty_fintype α
  exact LinearMap.ext fun f => by rw [fun_eq_sum_single f, map_sum]; simp [h]

private def linOfMat {k : Type u} {α : Type v} {β : Type w} [CommSemiring k] [Fintype α]
    (M : β → α → k) : (α → k) →ₗ[k] (β → k) where
  toFun f b := ∑ a, M b a * f a
  map_add' _ _ := funext fun _ => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := funext fun _ => by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, RingHom.id_apply]

private lemma linOfMat_single {k : Type u} {α : Type v} {β : Type w} [CommSemiring k] [Fintype α]
    [DecidableEq α] (M : β → α → k) (a : α) (b : β) :
    linOfMat M (Pi.single a 1) b = M b a := by simp [linOfMat, Pi.single_apply]

private noncomputable def tensorFunEquiv (k : Type u) [CommRing k] (α : Type v) (β : Type w)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    ((α → k) ⊗[k] (β → k)) ≃ₗ[k] (α × β → k) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ k (fun f u q => f q.1 * u q.2)
      (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
      (fun _ _ _ => funext fun _ => mul_add _ _ _)
      (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)))
    { toFun := fun h => ∑ a, ∑ b, h (a, b) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp_rw [Pi.smul_apply, smul_eq_mul, ← smul_smul,
        ← Finset.smul_sum, RingHom.id_apply] }
    (LinearMap.ext fun _ => funext fun ⟨_, _⟩ => by
      simp [map_sum, Finset.sum_apply, Pi.single_apply])
    (TensorProduct.ext' fun f u => by
      conv_rhs => rw [fun_eq_sum_single f, fun_eq_sum_single u]
      simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_smul, mul_comm]; rfl)

private lemma prod_single_eq {k : Type u} [CommSemiring k] {d n : ℕ} (I J : Fin n → Fin d) :
    (∏ t, (Pi.single (I t) (1 : k) : Fin d → k) (J t)) = if J = I then 1 else 0 :=
  if h : J = I then by subst h; simp else let ⟨t, ht⟩ := Function.ne_iff.mp h
    (Finset.prod_eq_zero (Finset.mem_univ t) (Pi.single_eq_of_ne ht _)).trans (if_neg h).symm

private noncomputable def piTensorCoord (k : Type u) [CommRing k] (d n : ℕ) :
    PiTensorProduct k (fun _ : Fin n => Fin d → k) ≃ₗ[k] ((Fin n → Fin d) → k) :=
  let ml : MultilinearMap k (fun _ : Fin n => Fin d → k) ((Fin n → Fin d) → k) :=
    { toFun := fun v I => ∏ s, v s (I s)
      map_update_add' := fun v t _ _ => funext fun I => by
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self,
          Pi.add_apply, add_mul, Finset.prod_congr rfl fun s hs =>
            congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hs) _ v) (I s)]
      map_update_smul' := fun v t _ _ => funext fun I => by
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self,
          Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.prod_congr rfl fun s hs =>
            congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hs) _ v) (I s)] }
  LinearEquiv.ofLinearMap (PiTensorProduct.lift ml)
    { toFun := fun f => ∑ I, f I • PiTensorProduct.tprod k fun t => Pi.single (I t) (1 : k)
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp_rw [Pi.smul_apply, smul_eq_mul, ← smul_smul,
        ← Finset.smul_sum, RingHom.id_apply] }
    (LinearMap.ext fun _ => funext fun _ => by simp [ml, Finset.sum_apply, prod_single_eq])
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, LinearMap.coe_mk, AddHom.coe_mk, ml, MultilinearMap.coe_mk]
      conv_rhs => rw [funext fun t => fun_eq_sum_single (v t)]
      rw [MultilinearMap.map_sum_finset]
      exact Finset.sum_congr rfl fun _ _ => (MultilinearMap.map_smul_univ _ _ _).symm))

private lemma piTensorCoord_tprod {k : Type u} [CommRing k] {d n : ℕ}
    (v : Fin n → Fin d → k) (I : Fin n → Fin d) :
    piTensorCoord k d n (PiTensorProduct.tprod k v) I = ∏ t, v t (I t) :=
  congrFun (PiTensorProduct.lift.tprod v) I

private lemma piTensorMap_comp {k : Type u} {V₁ : Type v} {V₂ : Type v'} {V₃ : Type w} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    {n : ℕ} (f : V₂ →ₗ[k] V₃) (g : V₁ →ₗ[k] V₂) :
    PiTensorProduct.map (fun _ : Fin n => f) ∘ₗ PiTensorProduct.map (fun _ => g) =
      PiTensorProduct.map (fun _ => f ∘ₗ g) :=
  PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp)

private def matTensorAct {k : Type u} [CommRing k] {d n : ℕ} (g : Matrix (Fin d) (Fin d) k) :
    Module.End k ((Fin n → Fin d) → k) :=
  linOfMat fun I J => ∏ t, g (I t) (J t)

private lemma piTensorCoord_map {k : Type u} [CommRing k] {d n : ℕ}
    (g : Matrix (Fin d) (Fin d) k) (x : PiTensorProduct k (fun _ : Fin n => Fin d → k)) :
    piTensorCoord k d n (PiTensorProduct.map (fun _ => g.mulVecLin) x) =
      matTensorAct g (piTensorCoord k d n x) :=
  LinearMap.congr_fun (f := (piTensorCoord k d n).toLinearMap ∘ₗ
      PiTensorProduct.map fun _ => g.mulVecLin)
    (g := matTensorAct g ∘ₗ (piTensorCoord k d n).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun _ => funext fun _ => by
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        PiTensorProduct.map_tprod, piTensorCoord_tprod, matTensorAct, linOfMat, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib)) x

private noncomputable def piTensorBasisEquiv {k : Type u} {V : Type v} [CommRing k]
    [AddCommGroup V] [Module k V] {d : ℕ} (eV : V ≃ₗ[k] (Fin d → k)) (n : ℕ) :
    PiTensorProduct k (fun _ : Fin n => V) ≃ₗ[k] ((Fin n → Fin d) → k) :=
  let e0 : PiTensorProduct k (fun _ : Fin n => V) ≃ₗ[k]
      PiTensorProduct k (fun _ : Fin n => Fin d → k) :=
    LinearEquiv.ofLinearMap (PiTensorProduct.map fun _ => eV.toLinearMap)
      (PiTensorProduct.map fun _ => eV.symm.toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp))
      (PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp))
  e0.trans (piTensorCoord k d n)

private lemma piTensorBasisEquiv_map {k : Type u} {V : Type v} [CommRing k]
    [AddCommGroup V] [Module k V] {d n : ℕ} (eV : V ≃ₗ[k] (Fin d → k)) (g : V →ₗ[k] V)
    (m : Matrix (Fin d) (Fin d) k) (hgm : eV.toLinearMap ∘ₗ g = m.mulVecLin ∘ₗ eV.toLinearMap)
    (x : PiTensorProduct k (fun _ : Fin n => V)) :
    piTensorBasisEquiv eV n (PiTensorProduct.map (fun _ => g) x) =
      matTensorAct m (piTensorBasisEquiv eV n x) :=
  (congrArg (piTensorCoord k d n) (LinearMap.congr_fun
    ((piTensorMap_comp (n := n) eV.toLinearMap g).trans
      (hgm ▸ (piTensorMap_comp m.mulVecLin eV.toLinearMap).symm)) x)).trans (piTensorCoord_map m _)

private def symKer (k : Type u) (V : Type v) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    Submodule k (PiTensorProduct k (fun _ : Fin n => V)) :=
  Submodule.span k {x | ∃ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    x = PiTensorProduct.tprod k (v ∘ σ) - PiTensorProduct.tprod k v}

private noncomputable def symMapQ {k : Type u} {V₁ : Type v} {V₂ : Type w} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] (n : ℕ)
    (f : V₁ →ₗ[k] V₂) :
    (PiTensorProduct k (fun _ : Fin n => V₁) ⧸ symKer k V₁ n) →ₗ[k]
      (PiTensorProduct k (fun _ : Fin n => V₂) ⧸ symKer k V₂ n) :=
  Submodule.mapQ (symKer k V₁ n) (symKer k V₂ n) (PiTensorProduct.map (fun _ => f))
    (Submodule.span_le.mpr fun _ ⟨σ, v, hx⟩ => by
      rw [hx, SetLike.mem_coe, Submodule.mem_comap, map_sub, PiTensorProduct.map_tprod,
        PiTensorProduct.map_tprod]
      exact Submodule.subset_span ⟨σ, fun t => f (v t), rfl⟩)

private lemma fin2_eq_one {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  fin_cases b; exacts [absurd rfl h, rfl]

private lemma choose_cast_ne {k : Type u} [Field k] [CharZero k] {m : ℕ} (j : Fin (m + 1)) :
    (m.choose j.val : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'

private def wt0 {m : ℕ} (s : Fin m → Fin 2) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun t => s t = 0).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

private lemma wt0_comp {m : ℕ} (s : Fin m → Fin 2) (σ : Equiv.Perm (Fin m)) :
    wt0 (s ∘ σ) = wt0 s := Fin.ext <| by
  simp only [wt0, Finset.card_filter]; exact Equiv.sum_comp σ fun t => if s t = 0 then 1 else 0

private lemma card_wt0 (m : ℕ) (j : Fin (m + 1)) :
    (Finset.univ.filter fun s : Fin m → Fin 2 => wt0 s = j).card = m.choose j.val := by
  rw [← (by simp : ((Finset.univ : Finset (Fin m)).powersetCard j.val).card = m.choose j.val)]
  refine Finset.card_bij (fun s _ => Finset.univ.filter fun t => s t = 0)
    (fun _ h => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      congrArg Fin.val (Finset.mem_filter.mp h).2⟩)
    (fun s₁ _ s₂ _ h => funext fun t => by
      have hi : s₁ t = 0 ↔ s₂ t = 0 := by simpa using Finset.ext_iff.mp h t
      exact if h0 : s₁ t = 0 then h0.trans (hi.mp h0).symm
        else (fin2_eq_one h0).trans (fin2_eq_one (mt hi.mpr h0)).symm)
    fun S hS => ⟨fun t => if t ∈ S then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.ext (by simp [wt0, (Finset.mem_powersetCard.mp hS).2])⟩, by ext; simp⟩

private lemma exists_wt0 {m : ℕ} (j : Fin (m + 1)) : ∃ s : Fin m → Fin 2, wt0 s = j :=
  let ⟨s, hs⟩ := Finset.card_pos.mp (card_wt0 m j ▸ Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))
  ⟨s, (Finset.mem_filter.mp hs).2⟩

private lemma exists_perm_of_wt0_eq {m : ℕ} {s₁ s₂ : Fin m → Fin 2} (h : wt0 s₁ = wt0 s₂) :
    ∃ σ : Equiv.Perm (Fin m), s₁ = s₂ ∘ σ := by
  have hc0 : Fintype.card {t // s₁ t = 0} = Fintype.card {t // s₂ t = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact congrArg Fin.val h
  let e0 : {t // s₁ t = 0} ≃ {t // s₂ t = 0} := Fintype.equivOfCardEq hc0
  let e1 : {t // s₁ t ≠ 0} ≃ {t // s₂ t ≠ 0} := Fintype.equivOfCardEq <| by
    simp only [Fintype.card_subtype_compl, hc0]
  let fn (t : Fin m) := if ht : s₁ t = 0 then (e0 ⟨t, ht⟩).1 else (e1 ⟨t, ht⟩).1
  refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp fun a b he => by
      dsimp only [fn] at he; split_ifs at he with ha hb hb
      · exact congrArg Subtype.val (e0.injective (Subtype.ext he))
      · exact absurd (he ▸ (e0 ⟨a, ha⟩).2) (e1 ⟨b, hb⟩).2
      · exact absurd (he ▸ (e0 ⟨b, hb⟩).2) (e1 ⟨a, ha⟩).2
      · exact congrArg Subtype.val (e1.injective (Subtype.ext he))),
    funext fun t => by
      change s₁ t = s₂ (fn t); dsimp only [fn]; split_ifs with ht
      · exact ht.trans (e0 ⟨t, ht⟩).2.symm
      · exact (fin2_eq_one ht).trans (fin2_eq_one (e1 ⟨t, ht⟩).2).symm⟩

private def symIncl (k : Type u) [CommRing k] (m : ℕ) :
    (Fin (m + 1) → k) →ₗ[k] ((Fin m → Fin 2) → k) :=
  { toFun := fun u s => u (wt0 s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def symProj (k : Type u) [Field k] (m : ℕ) :
    ((Fin m → Fin 2) → k) →ₗ[k] (Fin (m + 1) → k) where
  toFun f j := (m.choose j.val : k)⁻¹ * ∑ s with wt0 s = j, f s
  map_add' _ _ := funext fun _ => by simp_rw [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c _ := funext fun _ => by
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm _ c, RingHom.id_apply]

private lemma sum_wt0_const {k : Type u} [Semiring k] {m : ℕ} {f : (Fin m → Fin 2) → k}
    {j : Fin (m + 1)} (c : k) (h : ∀ s, wt0 s = j → f s = c) :
    (∑ s with wt0 s = j, f s) = (m.choose j.val : k) * c := by
  rw [Finset.sum_congr rfl fun s hs => h s (Finset.mem_filter.mp hs).2,
    Finset.sum_const, card_wt0, nsmul_eq_mul]

private lemma symProj_symIncl {k : Type u} [Field k] [CharZero k] (m : ℕ) (u : Fin (m + 1) → k) :
    symProj k m (symIncl k m u) = u := funext fun j =>
  (congrArg _ (sum_wt0_const (u j) fun _ => congrArg u)).trans
    (inv_mul_cancel_left₀ (choose_cast_ne j) _)

private noncomputable def sl2SymAct (k : Type u) [Field k] (m : ℕ) (g : Matrix (Fin 2) (Fin 2) k) :
    Module.End k (Fin (m + 1) → k) :=
  symProj k m ∘ₗ matTensorAct g ∘ₗ symIncl k m

private lemma symIncl_sl2SymAct {k : Type u} [Field k] [CharZero k] (m : ℕ)
    (g : Matrix (Fin 2) (Fin 2) k) (u : Fin (m + 1) → k) :
    symIncl k m (sl2SymAct k m g u) = matTensorAct g (symIncl k m u) := funext fun s₀ => by
  refine (congrArg _ (sum_wt0_const _ fun s hs => ?_)).trans
    (inv_mul_cancel_left₀ (choose_cast_ne (wt0 s₀)) _)
  obtain ⟨σ, rfl⟩ := exists_perm_of_wt0_eq hs
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun J => ?_
  change (∏ t, g (s₀ (σ t)) (J t)) * u (wt0 J) =
    (∏ t, g (s₀ t) (J (σ.symm t))) * u (wt0 (J ∘ σ.symm))
  rw [wt0_comp, ← Equiv.prod_comp σ fun t => g (s₀ t) (J (σ.symm t))]; simp

private noncomputable def symQuotCoord (k : Type u) [Field k] [CharZero k] (m : ℕ) :
    (PiTensorProduct k (fun _ : Fin m => Fin 2 → k) ⧸ symKer k (Fin 2 → k) m) ≃ₗ[k]
      (Fin (m + 1) → k) :=
  let eC := piTensorCoord k 2 m; let qK := symKer k (Fin 2 → k) m
  let qf := qK.mkQ ∘ₗ eC.symm.toLinearMap
  have hperm (s₁ s₂) (hs : wt0 s₁ = wt0 s₂) : qf (Pi.single s₁ 1) = qf (Pi.single s₂ 1) := by
    obtain ⟨σ, rfl⟩ := exists_perm_of_wt0_eq hs
    have he (s) : eC.symm (Pi.single s 1) =
        PiTensorProduct.tprod k fun t => Pi.single (s t) (1 : k) :=
      eC.injective (funext fun J => by
        rw [eC.apply_symm_apply, piTensorCoord_tprod, prod_single_eq, Pi.single_apply])
    exact (Submodule.Quotient.eq qK).mpr (by
      simp only [LinearEquiv.coe_coe, he]
      exact Submodule.subset_span ⟨σ, fun t => Pi.single (s₂ t) 1, rfl⟩)
  let toL := qK.liftQ (symProj k m ∘ₗ eC.toLinearMap) <|
    Submodule.span_le.mpr fun _ ⟨σ, v, hx⟩ => by
      rw [hx, SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      refine funext fun j => congrArg ((m.choose j.val : k)⁻¹ * ·) ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun s => ?_
      change (if wt0 s = j then piTensorCoord k 2 m _ s else 0) =
        if wt0 (s ∘ σ.symm) = j then piTensorCoord k 2 m _ (s ∘ σ.symm) else 0
      rw [wt0_comp, piTensorCoord_tprod, piTensorCoord_tprod]
      exact if_congr Iff.rfl ((Finset.prod_congr rfl fun _ _ => by simp).trans
        (Equiv.prod_comp σ fun t => v t (s (σ.symm t)))) rfl
  LinearEquiv.ofLinearMap toL (qf ∘ₗ symIncl k m)
    (LinearMap.ext fun u => (congrArg (symProj k m) (eC.apply_symm_apply _)).trans
      (symProj_symIncl m u))
    (LinearMap.ext (Quotient.ind fun x => by
      obtain ⟨f, rfl⟩ := eC.symm.surjective x
      change qf (symIncl k m (symProj k m (eC (eC.symm f)))) = qf f
      rw [eC.apply_symm_apply, fun_eq_sum_single f]; simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun s₀ _ => congrArg _ ?_
      rw [(funext fun s => by
          simp only [symIncl, symProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
            Finset.sum_apply, Pi.single_apply, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases h : wt0 s = wt0 s₀ <;> [simp [h]; simp [h, Ne.symm h]] :
          symIncl k m (symProj k m (Pi.single s₀ 1)) =
            (m.choose (wt0 s₀).val : k)⁻¹ • ∑ s with wt0 s = wt0 s₀, Pi.single s 1),
        map_smul, map_sum, Finset.sum_congr rfl fun s hs => hperm s s₀ (Finset.mem_filter.mp hs).2,
        Finset.sum_const, card_wt0, ← Nat.cast_smul_eq_nsmul k,
        inv_smul_smul₀ (choose_cast_ne (wt0 s₀))]))

private lemma symQuotCoord_map {k : Type u} [Field k] [CharZero k] (m : ℕ)
    (g : Matrix (Fin 2) (Fin 2) k)
    (z : PiTensorProduct k (fun _ : Fin m => Fin 2 → k) ⧸ symKer k (Fin 2 → k) m) :
    symQuotCoord k m (symMapQ m g.mulVecLin z) = sl2SymAct k m g (symQuotCoord k m z) := by
  obtain ⟨u, rfl⟩ := (symQuotCoord k m).symm.surjective z
  change symProj k m (piTensorCoord k 2 m (PiTensorProduct.map (fun _ => g.mulVecLin)
    ((piTensorCoord k 2 m).symm (symIncl k m u)))) = _
  rw [piTensorCoord_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma sl2Sym_gu {k : Type u} [Field k] [CharZero k] (n : ℕ) (a j : Fin (n + 1)) :
    sl2SymAct k n !![1, 1; 0, 1] (Pi.single a 1) j =
      if a.val ≤ j.val then (j.val.choose a.val : k) else 0 := by
  obtain ⟨s, hs⟩ := exists_wt0 j
  let gu : Matrix (Fin 2) (Fin 2) k := !![1, 1; 0, 1]
  have hpc : (∑ _ ∈ (Finset.univ.filter fun t => s t = 0).powersetCard a.val, (1 : k)) =
      if a.val ≤ j.val then (j.val.choose a.val : k) else 0 := by
    have hc : (Finset.univ.filter fun t => s t = 0).card = j.val := congrArg Fin.val hs
    rw [Finset.sum_const, Finset.card_powersetCard, hc, nsmul_eq_mul, mul_one]
    split_ifs with h <;> [rfl; simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]]
  have hact : sl2SymAct k n gu (Pi.single a 1) j =
      ∑ J, (∏ t, gu (s t) (J t)) * (Pi.single a (1 : k) : Fin (n + 1) → k) (wt0 J) := by
    simpa [symIncl, matTensorAct, linOfMat, hs] using
      congrFun (symIncl_sl2SymAct n gu (Pi.single a 1)) s
  rw [← hpc, hact]
  let fA (A : Finset (Fin n)) (t : Fin n) : Fin 2 := if t ∈ A then 0 else 1
  exact (Finset.sum_bij_ne_zero (fun A _ _ => fA A) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ h => Finset.ext fun t => by simpa [fA] using congrArg (· = 0) (congrFun h t))
    (fun J _ hne => ⟨Finset.univ.filter fun r => J r = 0, Finset.mem_powersetCard.mpr
      ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hsr => hne <| by
        rw [Finset.prod_eq_zero (Finset.mem_univ r)
          (by rw [fin2_eq_one hsr, (Finset.mem_filter.mp hr).2]; rfl), zero_mul]⟩,
        congrArg Fin.val (by_contra fun h => hne (by rw [Pi.single_eq_of_ne h, mul_zero]))⟩,
      one_ne_zero, funext fun r => by
        by_cases h0 : J r = 0 <;> [simp [fA, h0]; simp [fA, fin2_eq_one h0]]⟩)
    fun A hA _ => by
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
      rw [(Fin.ext (by simp [wt0, fA, hcard]) : wt0 (fA A) = a), Pi.single_eq_same, mul_one]
      refine (Finset.prod_eq_one fun r _ => ?_).symm
      by_cases hr : r ∈ A <;> [simp only [fA, if_pos hr, (Finset.mem_filter.mp (hsub hr)).2];
        (simp only [fA, if_neg hr]; generalize s r = b; fin_cases b)] <;> rfl).symm

private lemma sl2Sym_schur {k : Type u} [Field k] [CharZero k] (m m' : ℕ)
    (T : (Fin (m + 1) → k) →ₗ[k] (Fin (m' + 1) → k))
    (hT : ∀ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 →
      T ∘ₗ sl2SymAct k m g = sl2SymAct k m' g ∘ₗ T) :
    (m ≠ m' → T = 0) ∧ (∀ h : m = m', ∃ c : k, ∀ j : Fin (m + 1),
      T (Pi.single j 1) = c • Pi.single (j.cast (congrArg (· + 1) h)) 1) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  let gd : Matrix (Fin 2) (Fin 2) k := Matrix.diagonal ![2, 2⁻¹]
  have hgd (n) (v : Fin (n + 1) → k) (j : Fin (n + 1)) :
      sl2SymAct k n gd v j = (2 : k) ^ (2 * (j.val : ℤ) - n) * v j := by
    obtain ⟨s, rfl⟩ := exists_wt0 j
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun t => s t = 0
    rw [Finset.card_univ, Fintype.card_fin] at hc; change (wt0 s).val + _ = n at hc
    refine (congrFun (symIncl_sl2SymAct n gd v) s).trans ((sum_single_univ s fun s' hne =>
      let ⟨t, ht⟩ := Function.ne_iff.mp hne.symm
      mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t)
        (Matrix.diagonal_apply_ne (![2, 2⁻¹] : Fin 2 → k) ht)) _).trans ?_)
    simp_rw [(fun t => by generalize s t = b; fin_cases b <;> rfl : ∀ t, gd (s t) (s t) =
      if s t = 0 then (2 : k) else 2⁻¹), Finset.prod_ite, Finset.prod_const, inv_pow]
    change (2 : k) ^ (wt0 s).val * ((2 : k) ^ _)⁻¹ * _ = _
    rw [← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ h2]
    exact congrArg (· * _) (congrArg _ (by omega))
  have hwt (j : Fin (m + 1)) (j' : Fin (m' + 1)) (hne : T (Pi.single j 1) j' ≠ 0) :
      2 * (j.val : ℤ) - m = 2 * (j'.val : ℤ) - m' := by
    have h0 := congrFun (LinearMap.congr_fun (hT gd (by simp [gd, h2])) (Pi.single j 1)) j'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (funext fun l => by
      rw [hgd]; by_cases hl : l = j <;> simp [hl] : sl2SymAct k m gd _ =
      (2 : k) ^ (2 * (j.val : ℤ) - m) • Pi.single j 1), map_smul, Pi.smul_apply, smul_eq_mul,
      hgd] at h0
    have hz {a b : ℤ} (h : a < b) (e : (2 : k) ^ a = (2 : k) ^ b) :=
      (Nat.one_lt_pow (by omega : (b - a).toNat ≠ 0) Nat.one_lt_two).ne' <| Nat.cast_injective
        (R := k) (by rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          Int.toNat_of_nonneg (by omega), zpow_sub₀ h2, e, div_self (zpow_ne_zero _ h2)])
    have e := mul_right_cancel₀ hne h0
    exact by_contra fun h => (lt_or_gt_of_ne h).elim (hz · e) (hz · e.symm)
  have hsw (j) (j' : Fin (m' + 1)) (_ : 2 * (j.val : ℤ) - m = 2 * j'.val - m') :
      T (Pi.single j 1) = T (Pi.single j 1) j' • Pi.single j' 1 := funext fun l =>
    if hl : l = j' then by subst hl; simp else by
      simpa [Pi.single_eq_of_ne hl] using
        by_contra fun h => hl (Fin.ext (by have := hwt j l h; omega))
  have hrec (a : Fin (m + 1)) (j' : Fin (m' + 1))
      (he : 2 * ((a.val + 1 : ℕ) : ℤ) - m = 2 * j'.val - m') :
      (if h : a.val + 1 < m + 1 then ((a.val + 1 : ℕ) : k) * T (Pi.single ⟨a.val + 1, h⟩ 1) j'
        else 0) =
      if h : 0 < j'.val then (j'.val : k) * T (Pi.single a 1) ⟨j'.val - 1, by omega⟩ else 0 := by
    let gu : Matrix (Fin 2) (Fin 2) k := !![1, 1; 0, 1]
    have h0 (l : Fin (m + 1)) (hl : l.val ≠ a.val + 1) :
        sl2SymAct k m gu (Pi.single a 1) l * T (Pi.single l 1) j' = 0 :=
      mul_eq_zero_of_right _ (by_contra fun h => hl (by have := hwt l j' h; omega))
    trans T (sl2SymAct k m gu (Pi.single a 1)) j'
    · symm; conv_lhs => rw [fun_eq_sum_single (sl2SymAct k m gu (Pi.single a 1))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; split_ifs with h
      · rw [sum_single_univ ⟨a.val + 1, h⟩ fun l hl => h0 l (Fin.val_ne_of_ne hl)]
        simp [gu, sl2Sym_gu, Nat.choose_succ_self_right]
      · exact Finset.sum_eq_zero fun l _ => h0 l (by omega)
    · refine (congrFun (LinearMap.congr_fun (hT gu (by simp [gu, Matrix.det_fin_two])) _) j').trans
        ?_
      dsimp only [LinearMap.comp_apply]; split_ifs with h
      · have hch : j'.val.choose (j'.val - 1) = j'.val := by
          simpa [Nat.sub_add_cancel h] using Nat.choose_succ_self_right (j'.val - 1)
        rw [hsw a ⟨j'.val - 1, by omega⟩ (by dsimp; push_cast at he; omega), map_smul,
          Pi.smul_apply, smul_eq_mul, sl2Sym_gu, if_pos (by dsimp; omega)]
        dsimp only; simp [hch, mul_comm]
      · rw [(funext fun l => by_contra fun h1 => by have := hwt a l h1; push_cast at he; omega :
          T (Pi.single a 1) = 0), map_zero, Pi.zero_apply]
  refine ⟨fun hne => lin_eq_zero_of_single fun j => funext fun j' => ?_, fun h => ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · suffices ∀ d (j : Fin (m + 1)) (j' : Fin (m' + 1)), m - j.val = d → T (Pi.single j 1) j' = 0
        from this _ j j' rfl
      refine fun d => Nat.strongRecOn d fun _ ih j j' hd => by_contra fun h1 => ?_
      subst hd; have := hwt j j' h1; have hr := hrec j ⟨j'.val + 1, by omega⟩ (by dsimp; omega)
      rw [dif_pos (Nat.succ_pos _)] at hr
      exact mul_ne_zero (Nat.cast_ne_zero.mpr j'.val.succ_ne_zero) h1 <| by
        split_ifs at hr with h
        · rwa [ih _ (by dsimp; omega) ⟨j.val + 1, h⟩ _ rfl, mul_zero, eq_comm] at hr
        · exact hr.symm
    · suffices ∀ d (j : Fin (m + 1)) (j' : Fin (m' + 1)), j'.val = d → T (Pi.single j 1) j' = 0
        from this _ j j' rfl
      refine fun d => Nat.strongRecOn d fun _ ih j j' hd => by_contra fun h1 => ?_
      subst hd; have := hwt j j' h1; have hr := hrec ⟨j.val - 1, by omega⟩ j' (by dsimp; omega)
      rw [dif_pos (by dsimp; omega), (Fin.ext (by dsimp; omega) : ⟨j.val - 1 + 1, _⟩ = j)] at hr
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) h1 <| by
        split_ifs at hr with h
        · rwa [ih _ (by dsimp; omega) ⟨j.val - 1, by omega⟩ ⟨j'.val - 1, by omega⟩ rfl,
            mul_zero] at hr
        · exact hr
  · subst h; refine ⟨T (Pi.single 0 1) 0, fun j => ?_⟩
    suffices ∀ a (ha : a < m + 1), T (Pi.single ⟨a, ha⟩ 1) ⟨a, ha⟩ = T (Pi.single 0 1) 0 by
      simpa [this j.val j.isLt] using hsw j j rfl
    intro a; induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro ha; have hr := hrec ⟨a, by omega⟩ ⟨a + 1, ha⟩ (by dsimp)
      rw [dif_pos ha, dif_pos a.succ_pos] at hr
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.succ_ne_zero) hr).trans (ih (by omega))

private noncomputable def sl2IsoAct (k : Type u) [Field k] {r : ℕ} (c w : Fin r → ℕ)
    (g : {g : Matrix (Fin 2) (Fin 2) k // g.det = 1}) :
    Module.End k (∀ i, Fin (c i) → Fin (w i + 1) → k) where
  toFun f i p := sl2SymAct k (w i) g.1 (f i p)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private noncomputable def sl2IsoCommEquiv (k : Type u) [Field k] [CharZero k] {r : ℕ}
    (c w : Fin r → ℕ) (hw : Function.Injective w) :
    MultiMat k c ≃ₐ[k] commSubalg (sl2IsoAct k c w) :=
  let emb (i : Fin r) (q : Fin (c i)) (u : Fin (w i + 1) → k) :
      ∀ l, Fin (c l) → Fin (w l + 1) → k := Pi.single i (Pi.single q u)
  let toA : MultiMat k c →ₐ[k] commSubalg (sl2IsoAct k c w) :=
    { toFun := fun M => ⟨
        { toFun := fun f i p => ∑ q, M i p q • f i q
          map_add' := fun _ _ => by ext; simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun a _ => by ext; simp [Finset.mul_sum, mul_left_comm _ a] },
        fun _ => LinearMap.ext fun _ => funext fun _ => funext fun _ => by
          simp [sl2IsoAct, map_sum, map_smul]⟩
      map_one' := Subtype.ext (by ext; simp [Matrix.one_apply])
      map_zero' := Subtype.ext (by ext; simp)
      map_mul' := fun _ _ => Subtype.ext <| LinearMap.ext fun _ => funext fun _ => funext fun _ =>
        by simp_rw [Subalgebra.coe_mul, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
             Pi.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
           exact Finset.sum_comm
      map_add' := fun _ _ => Subtype.ext (by ext; simp [add_mul, Finset.sum_add_distrib])
      commutes' := fun _ => Subtype.ext (by ext; simp [Algebra.algebraMap_eq_smul_one,
        Matrix.one_apply]) }
  AlgEquiv.ofBijective toA ⟨
    fun _ _ h => funext fun i => Matrix.ext fun p q => by
      simpa [toA, emb, Finset.sum_apply, Pi.single_apply, apply_ite (fun f : Fin _ → k => f 0)]
        using congrFun (congrFun (congrFun (LinearMap.congr_fun (congrArg Subtype.val h)
          (emb i q (Pi.single 0 1))) i) p) 0,
    fun ⟨T, hT⟩ => by
      let blk (i l : Fin r) (p : Fin (c i)) (q : Fin (c l)) :
          (Fin (w l + 1) → k) →ₗ[k] (Fin (w i + 1) → k) :=
        { toFun := fun u => T (emb l q u) i p
          map_add' := fun _ _ => by simp [emb, Pi.single_add]
          map_smul' := fun _ _ => by simp [emb, Pi.single_smul] }
      have hsch (i l p q) := sl2Sym_schur (w l) (w i) (blk i l p q) fun g hg => LinearMap.ext
        fun u => congrFun (congrFun ((congrArg T (funext fun i' => funext fun p' => by
          by_cases h1 : i' = l <;> [subst h1; simp [emb, sl2IsoAct, h1]]
          by_cases h2 : p' = q <;> simp [emb, sl2IsoAct, h2] :
          emb l q (sl2SymAct k _ g u) = sl2IsoAct k c w ⟨g, hg⟩ (emb l q u))).trans
          (LinearMap.congr_fun (hT ⟨g, hg⟩) _)) i) p
      refine ⟨fun i p q => blk i i p q (Pi.single 0 1) 0,
        Subtype.ext (LinearMap.ext fun f => funext fun i => funext fun p => funext fun j₀ => ?_)⟩
      conv_rhs => rw [(funext fun l => funext fun q => funext fun j => by
        simp only [emb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_single_univ l fun _ h => by simp [h.symm]]
        simp [Pi.single_apply, apply_ite (fun f : Fin _ → k => f j)] :
        f = ∑ l, ∑ q, ∑ j, f l q j • emb l q (Pi.single j 1))]
      simp only [toA, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [sum_single_univ i fun l h => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun j _ =>
        mul_eq_zero_of_right _ <| by
          exact congrFun (LinearMap.congr_fun ((hsch i l p q).1 (hw.ne h)) (Pi.single j 1)) j₀]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨α, hα⟩ := (hsch i i p q).2 rfl
      have h' (j) : T (emb i q (Pi.single j 1)) i p = α • Pi.single j 1 := hα j
      simp [blk, h', Pi.single_apply, mul_comm]⟩

private noncomputable def sl2SymAct' (k : Type u) [Field k] :
    ∀ m, Matrix (Fin 2) (Fin 2) k → Module.End k (Fin m → k)
  | 0, _ => 0
  | m + 1, g => sl2SymAct k m g

private noncomputable def sl2ClebschGordan (k : Type u) [Field k] [CharZero k] (m : ℕ) :
    { e : ((Fin (m + 2) → k) × (Fin m → k)) ≃ₗ[k] (Fin 2 → Fin (m + 1) → k) //
      ∀ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 → ∀ u v b,
        e (sl2SymAct k (m + 1) g u, sl2SymAct' k m g v) b =
          ∑ b', g b b' • sl2SymAct k m g (e (u, v) b') } := by
  let toL : ((Fin (m + 2) → k) × (Fin m → k)) →ₗ[k] (Fin 2 → Fin (m + 1) → k) :=
    { toFun := fun p b j => if b = 0 then
        p.1 j.succ + if h : j.val < m then ((m - j.val : ℕ) : k) * p.2 ⟨j.val, h⟩ else 0
      else p.1 j.castSucc - if h : 0 < j.val then (j.val : k) * p.2 ⟨j.val - 1, by omega⟩ else 0
      map_add' := fun _ _ => funext fun _ => funext fun _ => by dsimp; split_ifs <;> ring
      map_smul' := fun _ _ => funext fun _ => funext fun _ => by dsimp; split_ifs <;> ring }
  have hinj : Function.Injective toL := (injective_iff_map_eq_zero toL).mpr fun ⟨u, v⟩ h0 => by
    have hat (b j) : toL (u, v) b j = 0 := congrFun (congrFun h0 b) j
    have hmid (l : Fin m) : u ⟨l.val + 1, by omega⟩ = 0 ∧ v l = 0 := by
      have h1 : u ⟨l.val + 1, by omega⟩ + ((m - l.val : ℕ) : k) * v l = 0 := by
        have := hat 0 ⟨l.val, by omega⟩
        simp only [toL, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, l.isLt, ↓reduceDIte] at this
        exact this
      have h2 : u ⟨l.val + 1, by omega⟩ - ((l.val + 1 : ℕ) : k) * v l = 0 := by
        have := hat 1 ⟨l.val + 1, by omega⟩
        simp only [toL, LinearMap.coe_mk, AddHom.coe_mk, one_ne_zero, ↓reduceIte, Nat.succ_pos',
          ↓reduceDIte] at this
        exact this
      have hv : v l = 0 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr m.succ_ne_zero) <| by
        rw [mul_zero, ← (by exact_mod_cast (by omega : m - l.val + (l.val + 1) = m + 1) :
          ((m - l.val : ℕ) : k) + (l.val + 1 : ℕ) = (m + 1 : ℕ))]; linear_combination h1 - h2
      exact ⟨by simpa [hv] using h1, hv⟩
    refine Prod.ext (funext fun i => ?_) (funext fun l => (hmid l).2)
    exact if h : i.val = 0 then (Fin.ext h : i = 0) ▸ by simpa [toL] using hat 1 0
      else if ht : i.val = m + 1 then
        (Fin.ext ht : i = Fin.last _) ▸ by simpa [toL, Fin.succ_last] using hat 0 (Fin.last _)
      else (congrArg u (Fin.ext (by dsimp; omega))).trans (hmid ⟨i.val - 1, by omega⟩).1
  refine ⟨LinearEquiv.ofBijective toL ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Module.finrank_pi_fintype]; omega)).mp hinj⟩,
    fun g hg u v b => funext fun j => ?_⟩
  obtain ⟨r₀, hr₀⟩ := exists_wt0 j
  let s : Fin (m + 1) → Fin 2 := Fin.cons b r₀
  let det2 : Matrix (Fin 2) (Fin 2) k := !![0, 1; -1, 0]
  let drop (t : Fin m) (q : Fin (m + 1) → Fin 2) (i : Fin (m - 1)) : Fin 2 :=
    q (((t.cast (Nat.sub_add_cancel t.pos).symm).succAbove i).cast (Nat.sub_add_cancel t.pos)).succ
  let wtd (t : Fin m) (q : Fin (m + 1) → Fin 2) : Fin m :=
    (wt0 (drop t q)).cast (Nat.sub_add_cancel t.pos)
  have hform (p) (q : Fin (m + 1) → Fin 2) : toL p (q 0) (wt0 (Fin.tail q)) =
      p.1 (wt0 q) + ∑ t : Fin m, det2 (q 0) (q t.succ) * p.2 (wtd t q) := by
    let jv := (wt0 (Fin.tail q)).val
    have hwq : (wt0 q).val = (if q 0 = 0 then 1 else 0) + jv := by
      simp_rw [jv, wt0, Finset.card_filter, Fin.tail]; exact Fin.sum_univ_succ _
    have hd (t : Fin m) : (if q t.succ = 0 then 1 else 0) + (wtd t q).val = jv := by
      rcases m with _ | m; · exact t.elim0
      simp_rw [jv, wtd, Fin.val_cast, wt0, Finset.card_filter, Fin.tail, drop]
      exact (Fin.sum_univ_succAbove (fun i : Fin (m + 1) => if q i.succ = 0 then 1 else 0) t).symm
    have hcf : (Finset.univ.filter fun t : Fin m => q t.succ ≠ 0).card = m - jv :=
      Nat.eq_sub_of_add_eq' <| (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun t : Fin m => q t.succ = 0).trans (by rw [Finset.card_univ, Fintype.card_fin])
    simp only [toL, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hq0 : q 0 = 0
    · have ht0 (t : Fin m) : det2 0 (q t.succ) * p.2 (wtd t q) =
          if q t.succ ≠ 0 then (if h : jv < m then p.2 ⟨jv, h⟩ else 0) else 0 := by
        by_cases ht : q t.succ = 0
        · rw [if_neg (not_not.mpr ht), ht]; exact zero_mul _
        · have hj : jv < m := by
            have := hcf ▸ Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
            omega
          rw [if_pos ht, fin2_eq_one ht, dif_pos hj, (by rfl : det2 0 1 = 1), one_mul]
          exact congrArg p.2 (Fin.ext (by simpa [ht] using hd t))
      simp only [hq0, ↓reduceIte, (Fin.ext (by simp [hwq, hq0]; omega) :
        (wt0 (Fin.tail q)).succ = wt0 q), add_right_inj, ht0, ← Finset.sum_filter,
        Finset.sum_const, hcf, nsmul_eq_mul]
      change (if h : jv < m then _ else 0) = _; split_ifs <;> [rfl; rw [mul_zero]]
    · have hq1 := fin2_eq_one hq0
      have ht1 (t : Fin m) : det2 1 (q t.succ) * p.2 (wtd t q) =
          if q t.succ = 0 then -(if h : 0 < jv then p.2 ⟨jv - 1, by omega⟩ else 0) else 0 := by
        by_cases ht : q t.succ = 0
        · have hj : 0 < jv :=
            Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
          rw [if_pos ht, ht, dif_pos hj, (by rfl : det2 1 0 = -1), neg_one_mul, neg_inj]
          exact congrArg p.2 (Fin.ext (by have := hd t; simp [ht] at this; dsimp; omega))
        · rw [if_neg ht, fin2_eq_one ht]; exact zero_mul _
      rw [if_neg hq0, (Fin.ext (by simp [hwq, hq0]; rfl) : (wt0 (Fin.tail q)).castSucc = wt0 q),
        sub_eq_add_neg, add_right_inj]
      simp_rw [hq1, ht1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change -(if h : 0 < jv then (jv : k) * _ else 0) = (jv : k) * _; split_ifs <;> ring
  let hcons := Fin.consEquiv fun _ : Fin (m + 1) => Fin 2
  have hact : ∑ b', g b b' * sl2SymAct k m g (toL (u, v) b') j =
      matTensorAct g (fun q => toL (u, v) (q 0) (wt0 (Fin.tail q))) s := by
    symm; change (∑ J : Fin (m + 1) → Fin 2, (∏ i, g (s i) (J i)) * _) = _
    rw [← hcons.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b' _ => ?_
    have hr : sl2SymAct k m g (toL (u, v) b') (wt0 r₀) =
        ∑ r, (∏ i, g (r₀ i) (r i)) * toL (u, v) b' (wt0 r) :=
      congrFun (symIncl_sl2SymAct m g (toL (u, v) b')) r₀
    rw [← hr₀, hr, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    change (∏ i, g (s i) (Fin.cons (α := fun _ => Fin 2) b' r i)) * toL (u, v) b' (wt0 r) = _
    rw [Fin.prod_univ_succ]; simp [s, mul_assoc]
  rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
  change toL (sl2SymAct k (m + 1) g u, sl2SymAct' k m g v) b j =
    ∑ b', g b b' * sl2SymAct k m g (toL (u, v) b') j
  rw [(fun p => by rw [← hr₀]; rfl : ∀ p, toL p b j = toL p (s 0) (wt0 (Fin.tail s))), hform, hact,
    (funext fun q => by simp [hform, symIncl, Finset.sum_apply] :
      (fun q => toL (u, v) (q 0) (wt0 (Fin.tail q))) =
        symIncl k (m + 1) u + ∑ t, fun q => det2 (q 0) (q t.succ) * v (wtd t q)),
    map_add, map_sum, Pi.add_apply, Finset.sum_apply, ← symIncl_sl2SymAct]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
  rcases m with _ | m; · exact t.elim0
  have hdet (a c) : (∑ x, ∑ y, g a x * g c y * det2 x y) = det2 a c := by
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hg
    simp_rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;> [
      exact (by dsimp [det2]; ring);
      exact (by dsimp [det2]; ring : _ = g 0 0 * g 1 1 - g 0 1 * g 1 0).trans hd;
      exact (by dsimp [det2]; ring : _ = -(g 0 0 * g 1 1 - g 0 1 * g 1 0)).trans (by rw [hd]; rfl);
      exact (by dsimp [det2]; ring)]
  rw [← hdet (s 0) (s t.succ), Finset.sum_mul]
  symm; change (∑ J : Fin (m + 2) → Fin 2, (∏ i, g (s i) (J i)) * _) = _
  rw [← hcons.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ q : Fin (m + 1) → Fin 2, (∏ i, g (s i) (Fin.cons (α := fun _ => Fin 2) x q i)) *
    (det2 x (q t) * v (wt0 fun i : Fin m => q (t.succAbove i)))) = _
  rw [← (t.insertNthEquiv fun _ : Fin (m + 1) => Fin 2).sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
  have hv : sl2SymAct k m g v (wt0 (drop t s)) = ∑ r, (∏ i, g (drop t s i) (r i)) * v (wt0 r) :=
    congrFun (symIncl_sl2SymAct m g v) (drop t s)
  change _ = _ * sl2SymAct k m g v (wt0 (drop t s)); rw [hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succ, Fin.prod_univ_succAbove _ t,
    Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, drop,
    Fin.cast_eq_self, mul_assoc, mul_left_comm (det2 x y)]; rfl

private lemma sl2SymAct_cast {k : Type u} [Field k] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (g : Matrix (Fin 2) (Fin 2) k) (u : Fin (m₂ + 1) → k) (i : Fin (m₁ + 1)) :
    sl2SymAct k m₂ g u (i.cast (congrArg (· + 1) hm)) =
      sl2SymAct k m₁ g (fun l => u (l.cast (congrArg (· + 1) hm))) i := by subst hm; rfl

private noncomputable def sl2StepEquiv (k : Type u) [Field k] [CharZero k] {r r' : ℕ}
    (c w : Fin r → ℕ) (c' w' : Fin r' → ℕ)
    (idx : (Σ s, Fin (c' s)) ≃ (Σ j, Fin (c j)) ⊕ (Σ j : {j // 0 < w j}, Fin (c j.1)))
    (hwL : ∀ j q, w' (idx.symm (.inl ⟨j, q⟩)).1 = w j + 1)
    (hwR : ∀ j q, w' (idx.symm (.inr ⟨j, q⟩)).1 + 1 = w j.1) :
    { e : (∀ s, Fin (c' s) → Fin (w' s + 1) → k) ≃ₗ[k]
        (Fin 2 → ∀ j, Fin (c j) → Fin (w j + 1) → k) //
      ∀ (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) f b,
        e (sl2IsoAct k c' w' ⟨g, hg⟩ f) b =
          ∑ b', g b b' • sl2IsoAct k c w ⟨g, hg⟩ (e f b') } := by
  let cg (m) := (sl2ClebschGordan k m).1
  let sL (j q) := idx.symm (.inl ⟨j, q⟩); let sR (j q) := idx.symm (.inr ⟨j, q⟩)
  let pL (f : ∀ s, Fin (c' s) → Fin (w' s + 1) → k) (j q) (i : Fin (w j + 2)) : k :=
    f (sL j q).1 (sL j q).2 (i.cast (congrArg (· + 1) (hwL j q).symm))
  let pR (f : ∀ s, Fin (c' s) → Fin (w' s + 1) → k) (j : Fin r) (q : Fin (c j)) (i : Fin (w j)) :
      k := f (sR ⟨j, Nat.zero_lt_of_lt i.isLt⟩ q).1 (sR ⟨j, Nat.zero_lt_of_lt i.isLt⟩ q).2
        (i.cast (hwR ⟨j, Nat.zero_lt_of_lt i.isLt⟩ q).symm)
  let invA (h : Fin 2 → ∀ j, Fin (c j) → Fin (w j + 1) → k) (x : Σ s, Fin (c' s)) :
      ∀ z, idx.symm z = x → Fin (w' x.1 + 1) → k
    | .inl ⟨j, q⟩, hz => fun i => ((cg (w j)).symm (h · j q)).1 (i.cast (by rw [← hz, hwL]))
    | .inr ⟨j, q⟩, hz => fun i => ((cg (w j.1)).symm (h · j.1 q)).2 (i.cast (by rw [← hz, hwR]))
  have haux (h x z) (hz : idx x = z) : invA h x (idx x) (idx.symm_apply_apply x) =
      invA h x z (idx.symm_apply_eq.mpr hz.symm) := by subst hz; rfl
  let inv (h) (s p) := invA h ⟨s, p⟩ (idx ⟨s, p⟩) (idx.symm_apply_apply _)
  refine ⟨{
    toFun := fun f b j q => cg (w j) (pL f j q, pR f j q) b, invFun := inv
    left_inv := fun f => funext fun s => funext fun p => by
      have hfc : ∀ (a b : Σ s, Fin (c' s)), a = b →
          ∀ (u : Fin (w' a.1 + 1)) (i : Fin (w' b.1 + 1)), u.val = i.val → f a.1 a.2 u = f b.1 b.2 i
        | _, _, rfl, _, _, h => congrArg _ (Fin.ext h)
      refine (fun z (hz : idx ⟨s, p⟩ = z) => ?_) _ rfl
      dsimp only [inv]; rw [haux _ _ _ hz]
      rcases z with ⟨j, q⟩ | ⟨j, q⟩ <;> exact funext fun i => by
        simp only [invA, cg, LinearEquiv.symm_apply_apply, pL, pR, sL, sR]
        exact hfc _ ⟨s, p⟩ (idx.symm_apply_eq.mpr hz.symm) _ i rfl
    right_inv := fun h => funext fun b => funext fun j => funext fun q => by
      have h1 : pL (inv h) j q = ((cg (w j)).symm (h · j q)).1 := funext fun _ => by
        dsimp only [pL, inv, sL]; rw [haux h _ _ (idx.apply_symm_apply _)]; rfl
      have h2 : pR (inv h) j q = ((cg (w j)).symm (h · j q)).2 := funext fun _ => by
        dsimp only [pR, inv, sR]; rw [haux h _ _ (idx.apply_symm_apply _)]; rfl
      dsimp only; rw [h1, h2, Prod.mk.eta, LinearEquiv.apply_symm_apply]
    map_add' := fun f₁ f₂ => funext fun b => funext fun j => funext fun q =>
      congrFun ((cg (w j)).map_add (pL f₁ j q, pR f₁ j q) (pL f₂ j q, pR f₂ j q)) b
    map_smul' := fun a f => funext fun b => funext fun j => funext fun q =>
      congrFun ((cg (w j)).map_smul a (pL f j q, pR f j q)) b },
    fun g hg f b => funext fun j => funext fun q => funext fun l => ?_⟩
  have h1 : pL (sl2IsoAct k c' w' ⟨g, hg⟩ f) j q = sl2SymAct k (w j + 1) g (pL f j q) :=
    funext fun i => sl2SymAct_cast (hwL j q).symm g _ i
  have h2 : pR (sl2IsoAct k c' w' ⟨g, hg⟩ f) j q = sl2SymAct' k (w j) g (pR f j q) := by
    have : ∀ m (hm : w j = m) (i : Fin m), pR (sl2IsoAct k c' w' ⟨g, hg⟩ f) j q (i.cast hm.symm) =
        sl2SymAct' k m g (fun l => pR f j q (l.cast hm.symm)) i
      | 0, _, i => i.elim0
      | m + 1, hm, i => sl2SymAct_cast
          (Nat.succ.inj ((hwR ⟨j, hm ▸ m.succ_pos⟩ q).trans hm).symm) g _ i
    exact funext (this (w j) rfl)
  simpa [cg, ← h1, ← h2, Finset.sum_apply, sl2IsoAct] using
    congrFun ((sl2ClebschGordan k (w j)).2 g hg (pL f j q) (pR f j q) b) l

private def sigmaFinSplit {r : ℕ} (c a b : Fin r → ℕ) (h : ∀ s, c s = a s + b s) :
    (Σ s, Fin (c s)) ≃ (Σ s, Fin (a s)) ⊕ (Σ s, Fin (b s)) :=
  (Equiv.sigmaCongrRight fun s => (finCongr (h s)).trans finSumFinEquiv.symm).trans
    (Equiv.sigmaSumDistrib _ _)

private def sigmaDiteEquiv {α β : Type} {P : α → Prop} [DecidablePred P] (f : β → ℕ)
    (e : {a : α // P a} ≃ β) :
    (Σ a, Fin (if h : P a then f (e ⟨a, h⟩) else 0)) ≃ Σ b, Fin (f b) where
  toFun x := have h : P x.1 := by_contra fun h => (x.2.cast (dif_neg h)).elim0
    ⟨e ⟨x.1, h⟩, x.2.cast (dif_pos h)⟩
  invFun y := ⟨(e.symm y.1).1, y.2.cast (by rw [dif_pos (e.symm y.1).2, e.apply_symm_apply])⟩
  left_inv x := by
    have h : P x.1 := by_contra fun h => (x.2.cast (dif_neg h)).elim0
    exact Sigma.ext (congrArg Subtype.val (e.symm_apply_apply ⟨x.1, h⟩))
      ((Fin.heq_ext_iff (by simp [h])).mpr rfl)
  right_inv y := Sigma.ext (e.apply_symm_apply y.1)
    ((Fin.heq_ext_iff (congrArg f (e.apply_symm_apply y.1))).mpr rfl)

private noncomputable def sl2TensorIso (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    { e : (∀ j : Fin (n / 2 + 1), Fin (ballotDims n j) → Fin (n - 2 * j.val + 1) → k) ≃ₗ[k]
        ((Fin n → Fin 2) → k) //
      ∀ (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) f,
        e (sl2IsoAct k (ballotDims n) (fun j => n - 2 * j.val) ⟨g, hg⟩ f) =
          matTensorAct g (e f) } := by
  induction n with
  | zero =>
    refine ⟨{
      toFun := fun f _ => f 0 ⟨0, Nat.one_pos⟩ 0, invFun := fun h _ _ _ => h Fin.elim0
      left_inv := fun _ => funext fun j => funext fun p => funext fun l => by
        obtain rfl := Fin.eq_zero j
        rw [(Fin.ext (Nat.lt_one_iff.mp p.isLt) : p = ⟨0, Nat.one_pos⟩), Fin.eq_zero l]
      right_inv := fun h => funext fun _ => congrArg h (Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun g _ f => funext fun s => by
        simpa [sl2IsoAct, Fin.eq_zero (wt0 _), symIncl, matTensorAct, linOfMat,
          Subsingleton.elim s Fin.elim0] using
            congrFun (symIncl_sl2SymAct 0 g (f 0 ⟨0, Nat.one_pos⟩)) Fin.elim0⟩
  | succ n ih =>
    obtain ⟨e₀, he₀⟩ := ih
    let eL : {s : Fin ((n + 1) / 2 + 1) // s.val < n / 2 + 1} ≃ Fin (n / 2 + 1) :=
      ⟨fun s => ⟨s.1.val, s.2⟩, fun j => ⟨⟨j.val, by omega⟩, j.isLt⟩, fun _ => rfl, fun _ => rfl⟩
    let eR : {s : Fin ((n + 1) / 2 + 1) // 0 < s.val ∧ 0 < n - 2 * (s.val - 1)} ≃
        {j : Fin (n / 2 + 1) // 0 < n - 2 * j.val} :=
      ⟨fun s => ⟨⟨s.1.val - 1, by have := s.2.2; omega⟩, s.2.2⟩,
       fun j => ⟨⟨j.1.val + 1, by have := j.2; omega⟩, j.1.val.succ_pos, j.2⟩,
       fun s => Subtype.ext (Fin.ext (Nat.sub_add_cancel s.2.1)), fun _ => rfl⟩
    have hrec (s : Fin ((n + 1) / 2 + 1)) : ballotDims (n + 1) s =
        (if h : s.val < n / 2 + 1 then ballotDims n (eL ⟨s, h⟩) else 0) +
        (if h : 0 < s.val ∧ 0 < n - 2 * (s.val - 1) then ballotDims n (eR ⟨s, h⟩).1 else 0) := by
      rcases s with ⟨_ | t, hst⟩
      · simp [ballotDims, eL]
      · dsimp only at hst ⊢
        have h2 : 0 < t + 1 ∧ 0 < n - 2 * t := ⟨t.succ_pos, by omega⟩
        simp only [eL, eR, Equiv.coe_fn_mk, Nat.add_sub_cancel, h2, and_self, ↓reduceDIte,
          ballotDims, t.succ_ne_zero, ↓reduceIte]
        by_cases h1 : t + 1 < n / 2 + 1 <;> simp only [h1, ↓reduceDIte, zero_add]
        · exact ballot_step n (t + 1) t.succ_pos (by omega)
        · rcases t with _ | t
          · obtain rfl : n = 1 := by omega
            simp
          · have hp := ballotDims_pos_nat n (t + 1) (by omega)
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hp ⊢
            rw [Nat.choose_succ_succ, Nat.choose_succ_succ n t,
              ← Nat.choose_symm (by omega : t + 1 ≤ n), (by omega : n - (t + 1) = t + 2)]
            exact Nat.add_sub_add_right _ _ _
    obtain ⟨midE, hmid⟩ := sl2StepEquiv k (ballotDims n) (fun j => n - 2 * j.val)
      (ballotDims (n + 1)) (fun s => n + 1 - 2 * s.val)
      ((sigmaFinSplit _ _ _ hrec).trans ((sigmaDiteEquiv (ballotDims n) eL).sumCongr
        (sigmaDiteEquiv (fun j => ballotDims n j.1) eR)))
      (fun j _ => by change n + 1 - 2 * j.val = _; omega)
      (fun j _ => by change n + 1 - 2 * (j.1.val + 1) + 1 = _; have := j.2; omega)
    refine ⟨midE.trans ((LinearEquiv.piCongrRight fun _ => e₀).trans
      { toFun := fun h s => h (s 0) (Fin.tail s), invFun := fun f b r => f (Fin.cons b r)
        left_inv := fun _ => rfl, right_inv := fun _ => by ext; simp
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }),
      fun g hg f => funext fun s => ?_⟩
    change e₀ (midE (sl2IsoAct k _ _ ⟨g, hg⟩ f) (s 0)) (Fin.tail s) = _
    rw [hmid, map_sum, Finset.sum_apply]
    conv_rhs => change ∑ J, _; rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    simp only [map_smul, he₀, Pi.smul_apply, smul_eq_mul, matTensorAct, linOfMat, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.mul_sum, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]; rfl

private noncomputable def sl2BlobIso (k : Type u) [Field k] [CharZero k] (n s : ℕ) (hsn : s ≤ n) :
    { e : (∀ j : Fin (s + 1), Fin (s.choose j.val) → Fin (n - s + 2 * j.val + 1) → k) ≃ₗ[k]
        (((Fin s → Fin 2) × Fin (n + 1)) → k) //
      ∀ (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) f q,
        e (sl2IsoAct k (fun j => s.choose j.val) (fun j => n - s + 2 * j.val) ⟨g, hg⟩ f) q =
          ∑ r, (∏ t, g (q.1 t) (r t)) * sl2SymAct k n g (fun l => e f (r, l)) q.2 } := by
  induction s with
  | zero =>
    refine ⟨{
      toFun := fun f q => f 0 ⟨0, Nat.one_pos⟩ (q.2.cast (by simp))
      invFun := fun h _ _ l => h (Fin.elim0, l.cast (by simp))
      left_inv := fun _ => funext fun j => funext fun p => funext fun _ => by
        obtain rfl := Fin.eq_zero j
        obtain rfl : p = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); rfl
      right_inv := fun _ => funext fun ⟨r, _⟩ => by rw [Subsingleton.elim r Fin.elim0]; rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun _ _ _ ⟨r, _⟩ => by simp [Subsingleton.elim r Fin.elim0, sl2IsoAct]⟩
  | succ s ih =>
    obtain ⟨e₀, he₀⟩ := ih (by omega)
    let eL : {a : Fin (s + 2) // 0 < a.val} ≃ Fin (s + 1) :=
      ⟨fun a => ⟨a.1.val - 1, by omega⟩, fun j => ⟨j.succ, j.val.succ_pos⟩,
       fun a => Subtype.ext (Fin.ext (Nat.sub_add_cancel a.2)), fun _ => rfl⟩
    let eR : {a : Fin (s + 2) // a.val < s + 1} ≃ {j : Fin (s + 1) // 0 < n - s + 2 * j.val} :=
      ⟨fun a => ⟨⟨a.1.val, a.2⟩, by omega⟩, fun j => ⟨j.1.castSucc, j.1.isLt⟩,
       fun _ => rfl, fun _ => rfl⟩
    have hrec (a : Fin (s + 2)) : (s + 1).choose a.val =
        (if h : 0 < a.val then s.choose (eL ⟨a, h⟩).val else 0) +
        (if h : a.val < s + 1 then s.choose (eR ⟨a, h⟩).1.val else 0) := by
      rcases a with ⟨_ | m, ha⟩
      · simp [eR]
      · by_cases hm : m + 1 < s + 1 <;>
          [simp [eL, eR, hm, Nat.choose_succ_succ]; simp [eL, (by omega : m = s)]]
    obtain ⟨midE, hmid⟩ := sl2StepEquiv k (fun j => s.choose j.val) (fun j => n - s + 2 * j.val)
      (fun a => (s + 1).choose a.val) (fun a => n - (s + 1) + 2 * a.val)
      ((sigmaFinSplit _ _ _ hrec).trans ((sigmaDiteEquiv (fun j => s.choose j.val) eL).sumCongr
        (sigmaDiteEquiv (fun j => s.choose j.1.val) eR)))
      (fun j _ => by change n - (s + 1) + 2 * (j.val + 1) = _; omega)
      (fun j _ => by change n - (s + 1) + 2 * j.1.val + 1 = _; omega)
    refine ⟨midE.trans ((LinearEquiv.piCongrRight fun _ => e₀).trans
      { toFun := fun h q => h (q.1 0) (Fin.tail q.1, q.2)
        invFun := fun f b q => f (Fin.cons b q.1, q.2)
        left_inv := fun _ => rfl, right_inv := fun _ => funext fun ⟨_, _⟩ => by simp
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }), fun g hg f ⟨r₀, l₀⟩ => ?_⟩
    change e₀ (midE (sl2IsoAct k _ _ ⟨g, hg⟩ f) (r₀ 0)) (Fin.tail r₀, l₀) = _
    rw [hmid, map_sum, Finset.sum_apply]
    conv_rhs => rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, he₀, Finset.mul_sum, Fin.consEquiv_apply,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]; rfl

private lemma blobDims_sum_sq (n : ℕ) :
    ∑ j : Fin (n + 1), blobDims n j ^ 2 = (2 * n).choose n := by
  dsimp only [blobDims]
  rw [Fin.sum_univ_eq_sum_range (fun k => n.choose k ^ 2), two_mul, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun _ hk => by
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sq]

private lemma ballotDims_sum_sq (n : ℕ) :
    ∑ j : Fin (n / 2 + 1), ballotDims n j ^ 2 = (2 * n).choose n / (n + 1) := by
  rcases n with _ | m
  · simp [ballotDims]
  set N := m + 1
  let f (j : ℕ) : ℤ := N.choose j - if j = 0 then 0 else N.choose (j - 1)
  have hsym (j) (hj : j ≤ N) : f (N + 1 - j) = -f j := by
    rcases j with _ | j
    · simp [f]
    · rcases eq_or_ne j N with rfl | hne
      · simp [f]
      · simp only [f, (by omega : N + 1 - (j + 1) = N - j), if_neg (by omega : N - j ≠ 0),
          j.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          ← Nat.choose_symm (by omega : N - j - 1 ≤ N), (by omega : N - (N - j - 1) = j + 1),
          Nat.choose_symm (by omega : j ≤ N)]; ring
  have hfull : (∑ j ∈ Finset.range (N + 2), f j ^ 2) =
      2 * ∑ j : Fin (N / 2 + 1), (ballotDims N j : ℤ) ^ 2 := by
    have hfp (j : Fin (N / 2 + 1)) : (ballotDims N j : ℤ) = f j.val := by
      rcases j with ⟨_ | k, hk⟩
      · simp [f, ballotDims]
      · have hp := ballotDims_pos_nat N (k + 1) (by omega)
        simp only [f, ballotDims, k.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hp ⊢; omega
    simp_rw [hfp]; rw [Fin.sum_univ_eq_sum_range fun k => f k ^ 2, two_mul,
      (by omega : N + 2 = (N / 2 + 1 + N % 2) + (N / 2 + 1)), Finset.sum_range_add,
      ← Finset.sum_range_reflect fun k => f (N / 2 + 1 + N % 2 + k) ^ 2]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      rw [(by omega : N / 2 + 1 + N % 2 + (N / 2 + 1 - 1 - j) = N + 1 - j), hsym j (by omega),
        neg_sq])
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
    · rw [h0, add_zero]
    · have hm := hsym (N / 2 + 1) (by omega)
      rw [(by omega : N + 1 - (N / 2 + 1) = N / 2 + 1)] at hm
      rw [h1, Finset.sum_range_succ, (by linarith : f (N / 2 + 1) = 0), zero_pow two_ne_zero,
        add_zero]
  have hsq : ∑ j ∈ Finset.range (N + 1), N.choose j ^ 2 = (2 * N).choose N :=
    (Fin.sum_univ_eq_sum_range (fun k => N.choose k ^ 2) _).symm.trans (blobDims_sum_sq N)
  have hsh : ∑ j ∈ Finset.range N, N.choose (j + 1) * N.choose j = (2 * N).choose m := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      rw [mul_comm, ← Nat.choose_symm (by omega : m - j ≤ N)]; congr 2; omega
  have hexp : (∑ j ∈ Finset.range (N + 2), f j ^ 2) =
      2 * ((2 * N).choose N : ℤ) - 2 * (2 * N).choose m := by
    rw [← hsq, ← hsh]; push_cast; rw [Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_congr rfl fun j _ => (by simp [f]; ring : f (j + 1) ^ 2 =
        (N.choose (j + 1) : ℤ) ^ 2 + (N.choose j : ℤ) ^ 2 - 2 * (N.choose (j + 1) * N.choose j))]
    have ha := Finset.sum_range_succ' (fun j => (N.choose j : ℤ) ^ 2) N
    have hb := Finset.sum_range_succ (fun j => (N.choose j : ℤ) ^ 2) N
    simp only [f, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.choose_zero_right,
      Nat.choose_succ_self, Nat.choose_self, Nat.cast_one, Nat.cast_zero, one_pow, sub_eq_add_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at ha hb ⊢; linarith
  have hc : ((2 * N).choose N : ℤ) * N = (2 * N).choose m * (N + 1) := by
    exact_mod_cast (by simpa [(by omega : 2 * N - m = N + 1)] using
      Nat.choose_succ_right_eq (2 * N) m : (2 * N).choose N * N = (2 * N).choose m * (N + 1))
  refine (Nat.div_eq_of_eq_mul_right N.succ_pos (Nat.cast_injective (R := ℤ) ?_)).symm
  push_cast; nlinarith [hfull.symm.trans hexp]

private noncomputable def sl2CommTransport {k : Type u} {V : Type v} {W₁ : Type v'} {W₂ : Type u}
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂] (bV : Module.Basis (Fin 2) k V) (eW : W₁ ≃ₗ[k] W₂)
    (α₁ : {g : V ≃ₗ[k] V // LinearMap.det g.toLinearMap = 1} → Module.End k W₁)
    (α₂ : {m : Matrix (Fin 2) (Fin 2) k // m.det = 1} → Module.End k W₂)
    (htw : ∀ g m, bV.equivFun.toLinearMap ∘ₗ g.1.toLinearMap =
      m.1.mulVecLin ∘ₗ bV.equivFun.toLinearMap → ∀ z, eW (α₁ g z) = α₂ m (eW z)) :
    commSubalg α₁ ≃ₐ[k] commSubalg α₂ :=
  commSubalgCongr eW
    (fun ⟨m, hm⟩ =>
      let gE : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) := LinearEquiv.ofLinearMap m.mulVecLin
        m.adjugate.mulVecLin
        (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hm])
        (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hm])
      ⟨⟨bV.equivFun.trans (gE.trans bV.equivFun.symm),
        (LinearMap.det_conj gE.toLinearMap bV.equivFun.symm).trans ((LinearMap.det_toLin' m).trans
          hm)⟩, htw _ ⟨m, hm⟩ (LinearMap.ext fun v => bV.equivFun.apply_symm_apply _)⟩)
    fun ⟨g, hg⟩ => ⟨⟨LinearMap.toMatrix bV bV g.toLinearMap,
      (LinearMap.det_toMatrix bV _).trans hg⟩, htw ⟨g, hg⟩ _
        (LinearMap.ext fun v => (LinearMap.toMatrix_mulVec_repr bV bV g.toLinearMap v).symm)⟩

private noncomputable def tlAlgEquiv (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : Module.finrank k V = 2) (n : ℕ) :
    commSubalg (fun g : {g : V ≃ₗ[k] V // LinearMap.det g.toLinearMap = 1} =>
      PiTensorProduct.map (fun _ : Fin n => g.1.toLinearMap)) ≃ₐ[k]
    MultiMat k (ballotDims n) :=
  let bV := Module.finBasisOfFinrankEq k V hV; let ⟨eI, heI⟩ := sl2TensorIso k n
  let w (j : Fin (n / 2 + 1)) := n - 2 * j.val
  (sl2CommTransport bV (piTensorBasisEquiv bV.equivFun n) _ (fun m => matTensorAct m.1)
    fun g m => piTensorBasisEquiv_map bV.equivFun g.1.toLinearMap m.1).trans
    ((commSubalgCongr (α₁ := sl2IsoAct k (ballotDims n) w)
      (α₂ := fun m : {m : Matrix (Fin 2) (Fin 2) k // m.det = 1} => matTensorAct m.1) eI
      (fun m => ⟨m, heI m.1 m.2⟩) fun m => ⟨m, heI m.1 m.2⟩).symm.trans
      (sl2IsoCommEquiv k (ballotDims n) w fun _ _ h => Fin.ext (by dsimp [w] at h; omega)).symm)

private noncomputable def blobAlgEquiv (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : Module.finrank k V = 2) (n : ℕ) :
    commSubalg (fun g : {g : V ≃ₗ[k] V // LinearMap.det g.toLinearMap = 1} =>
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin n => g.1.toLinearMap))
        (symMapQ n g.1.toLinearMap)) ≃ₐ[k]
    MultiMat k (blobDims n) := by
  let bV := Module.finBasisOfFinrankEq k V hV; let eV := bV.equivFun
  let eR0 : (PiTensorProduct k (fun _ : Fin n => V) ⧸ symKer k V n) ≃ₗ[k]
      (PiTensorProduct k (fun _ : Fin n => Fin 2 → k) ⧸ symKer k (Fin 2 → k) n) :=
    LinearEquiv.ofLinearMap (symMapQ n eV.toLinearMap) (symMapQ n eV.symm.toLinearMap)
      (LinearMap.ext (Quotient.ind fun x => congrArg Submodule.Quotient.mk <|
        PiTensorProduct.induction_on' x (fun _ _ => by simp [PiTensorProduct.map_tprod])
          fun _ _ h1 h2 => by simp only [map_add, h1, h2]))
      (LinearMap.ext (Quotient.ind fun x => congrArg Submodule.Quotient.mk <|
        PiTensorProduct.induction_on' x (fun _ _ => by simp [PiTensorProduct.map_tprod])
          fun _ _ h1 h2 => by simp only [map_add, h1, h2]))
  let eR := eR0.trans (symQuotCoord k n)
  let bAct (m : {m : Matrix (Fin 2) (Fin 2) k // m.det = 1}) :
      Module.End k (((Fin n → Fin 2) × Fin (n + 1)) → k) :=
    { toFun := fun h q => ∑ r, (∏ t, m.1 (q.1 t) (r t)) * sl2SymAct k n m.1 (fun l => h (r, l)) q.2
      map_add' := fun f₁ f₂ => funext fun _ => by
        have ha (r) : sl2SymAct k n m.1 (fun l => (f₁ + f₂) (r, l)) =
            sl2SymAct k n m.1 (fun l => f₁ (r, l)) + sl2SymAct k n m.1 (fun l => f₂ (r, l)) :=
          (sl2SymAct k n m.1).map_add _ _
        simp_rw [ha, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => funext fun _ => by
        have hs (r) : sl2SymAct k n m.1 (fun l => (c • f) (r, l)) =
            c • sl2SymAct k n m.1 (fun l => f (r, l)) := (sl2SymAct k n m.1).map_smul c _
        simp_rw [hs, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
          RingHom.id_apply] }
  obtain ⟨eI, heI⟩ := sl2BlobIso k n n le_rfl
  let w (j : Fin (n + 1)) := n - n + 2 * j.val
  refine (sl2CommTransport bV ((TensorProduct.congr (piTensorBasisEquiv eV n) eR).trans
    (tensorFunEquiv k _ _)) _ bAct fun g m hgm z => TensorProduct.inductionOn z
      (fun x y => funext fun ⟨r₀, l₀⟩ => ?_) fun _ _ h1 h2 => by simp only [map_add, h1, h2]).trans
    ((commSubalgCongr (α₁ := sl2IsoAct k (blobDims n) w) (α₂ := bAct) eI
      (fun m => ⟨m, fun f => funext (heI m.1 m.2 f)⟩)
      fun m => ⟨m, fun f => funext (heI m.1 m.2 f)⟩).symm.trans
      (sl2IsoCommEquiv k (blobDims n) w fun _ _ h => Fin.ext (by dsimp [w] at h; omega)).symm)
  have hy : eR (symMapQ n g.1.toLinearMap y) = sl2SymAct k n m.1 (eR y) := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hc := LinearMap.congr_fun ((piTensorMap_comp (n := n) eV.toLinearMap g.1.toLinearMap).trans
      (hgm ▸ (piTensorMap_comp m.1.mulVecLin eV.toLinearMap).symm)) w
    simp only [LinearMap.comp_apply] at hc
    exact (congrArg (fun u => symQuotCoord k n (Submodule.Quotient.mk u)) hc).trans
      (symQuotCoord_map n m.1 (Submodule.Quotient.mk _))
  change piTensorBasisEquiv eV n _ r₀ * eR _ l₀ = _
  rw [piTensorBasisEquiv_map eV g.1.toLinearMap m.1 hgm, hy]
  change (∑ r, (∏ t, m.1 (r₀ t) (r t)) * piTensorBasisEquiv eV n x r) * _ =
    ∑ r, (∏ t, m.1 (r₀ t) (r t)) * sl2SymAct k n m.1 (piTensorBasisEquiv eV n x r • eR y) l₀
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

private lemma permRepr_single {k : Type u} [Semiring k] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) k).repr (MonoidAlgebra.single σ 1) τ =
      if σ = τ then 1 else 0 := by
  change (MonoidAlgebra.basis _ k).repr (MonoidAlgebra.basis _ k σ) τ = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

private def permEnd (k : Type u) [CommRing k] (d r : ℕ) :
    Equiv.Perm (Fin r) →* Module.End k ((Fin r → Fin d) → k) where
  toFun σ := { toFun := fun f I => f (I ∘ σ), map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl }
  map_one' := rfl; map_mul' _ _ := rfl

private lemma permEnd_comm {k : Type u} [CommRing k] {d r : ℕ} (σ : Equiv.Perm (Fin r))
    (g : Matrix (Fin d) (Fin d) k) :
    permEnd k d r σ ∘ₗ matTensorAct g = matTensorAct g ∘ₗ permEnd k d r σ :=
  LinearMap.ext fun f => funext fun I =>
    Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun J => by
      change (∏ t, g (I (σ t)) (J t)) * f J =
        (∏ t, g (I t) (J (σ.symm t))) * f (fun t => J (σ.symm (σ t)))
      simp only [Equiv.symm_apply_apply]; congr 1
      rw [← Equiv.prod_comp σ fun t => g (I t) (J (σ.symm t))]; simp

private lemma permLift_eval {k : Type u} [CommRing k] {d r : ℕ} (hrd : r ≤ d)
    (x : MonoidAlgebra k (Equiv.Perm (Fin r))) (σ : Equiv.Perm (Fin r)) :
    MonoidAlgebra.lift k _ _ (permEnd k d r) x (Pi.single (Fin.castLE hrd) 1)
      (Fin.castLE hrd ∘ σ.symm) = (MonoidAlgebra.basis _ k).repr x σ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [h1, h2]
  | single τ c =>
    rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      (by simp : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ 1),
      map_smul, Finsupp.smul_apply, smul_eq_mul, permRepr_single]
    refine congrArg (c * ·) (by
      change (Pi.single (Fin.castLE hrd) (1 : k) : _ → k) (Fin.castLE hrd ∘ σ.symm ∘ τ) = _
      rw [Pi.single_apply]; exact if_congr ⟨fun h => Equiv.ext fun t => by
        simpa using congrArg σ (Fin.castLE_injective hrd (congrFun h t)), fun h => by
          subst h; exact funext fun t => congrArg (Fin.castLE hrd) (τ.symm_apply_apply t)⟩ rfl rfl)

private abbrev GLComm (k : Type u) [CommRing k] (d r : ℕ) :=
  @commSubalg k ((Fin r → Fin d) → k) (Matrix (Fin d) (Fin d) k)ˣ _ _ _
    fun g => matTensorAct (k := k) (d := d) (n := r) g.val

private lemma glComm_mat {k : Type u} [Field k] [CharZero k] {d r : ℕ}
    (S : GLComm k d r) (A : Matrix (Fin d) (Fin d) k) (I J : Fin r → Fin d) :
    S.1 (matTensorAct A (Pi.single I 1)) J = matTensorAct A (S.1 (Pi.single I 1)) J := by
  let _ := Classical.decEq k
  let g (c : k) := Matrix.scalar (Fin d) c + A
  let ep (a b) : Polynomial k := (if a = b then Polynomial.X else 0) + Polynomial.C (A a b)
  let q : Polynomial k := ∑ K : Fin r → Fin d, (Polynomial.C (S.1 (Pi.single K 1) J) *
    (∏ t, ep (K t) (I t)) - Polynomial.C (S.1 (Pi.single I 1) K) * ∏ t, ep (J t) (K t))
  have hq (c : k) : q.eval c =
      S.1 (matTensorAct (g c) (Pi.single I 1)) J - matTensorAct (g c) (S.1 (Pi.single I 1)) J := by
    have hep (a b) : (ep a b).eval c = g c a b := by
      by_cases h : a = b <;> simp [ep, g, Matrix.scalar_apply, h]
    conv_rhs => rw [fun_eq_sum_single (matTensorAct (g c) (Pi.single I 1))]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_C, hep, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, matTensorAct, linOfMat_single, Finset.sum_sub_distrib,
      mul_comm (S.1 _ _)]; rfl
  have hq0 : q = 0 := by_contra fun hqn => by
    let p := (-A).charpoly * q
    have hpn := mul_ne_zero (-A).charpoly_monic.ne_zero hqn
    have h1 := (Finset.card_le_card (s := (Finset.range (p.natDegree + 1)).image (Nat.cast : ℕ → k))
      (t := p.roots.toFinset) fun _ hc => by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hc
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpn, Polynomial.IsRoot, Polynomial.eval_mul]
        rcases eq_or_ne ((-A).charpoly.eval (n : k)) 0 with hd | hd
        · rw [hd, zero_mul]
        · rw [Matrix.eval_charpoly, sub_neg_eq_add] at hd
          have hu := (Matrix.isUnit_iff_isUnit_det (g n)).mpr (IsUnit.mk0 _ hd)
          have hs : S.1 (matTensorAct (g n) (Pi.single I 1)) J =
              matTensorAct (g n) (S.1 (Pi.single I 1)) J := by
            simpa [hu.unit_spec] using
              congrFun (LinearMap.congr_fun (S.2 hu.unit) (Pi.single I 1)) J
          rw [hq, sub_eq_zero.mpr hs, mul_zero]).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1; omega
  exact sub_eq_zero.mp (by simpa [hq0, g] using (hq 0).symm)

private noncomputable def glSchurWeyl (k : Type u) [Field k] [CharZero k] {d r : ℕ} (hrd : r ≤ d) :
    MonoidAlgebra k (Equiv.Perm (Fin r)) ≃ₐ[k] GLComm k d r := by
  let Φ : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] GLComm k d r := MonoidAlgebra.lift k _ _
    { toFun := fun σ => ⟨permEnd k d r σ, fun g => permEnd_comm σ g.val⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hΦ (x) : (Φ x).1 = MonoidAlgebra.lift k _ _ (permEnd k d r) x := by
    induction x using MonoidAlgebra.induction_linear <;> simp_all [Φ]
  let I₀ : Fin r → Fin d := Fin.castLE hrd
  have hI₀ := Fin.castLE_injective hrd
  refine AlgEquiv.ofBijective Φ ⟨fun x y h => (MonoidAlgebra.basis _ k).repr.injective
    (Finsupp.ext fun σ => by
      rw [← permLift_eval hrd x σ, ← permLift_eval hrd y σ, ← hΦ, ← hΦ, h]), fun T => ?_⟩
  let x : MonoidAlgebra k (Equiv.Perm (Fin r)) :=
    ∑ σ, T.1 (Pi.single I₀ 1) (I₀ ∘ σ.symm) • MonoidAlgebra.single σ 1
  refine ⟨x, Subtype.ext (sub_eq_zero.mp ?_).symm⟩
  set S : GLComm k d r := T - Φ x
  have hS0 : S.1 (Pi.single I₀ 1) = 0 := funext fun J => by_contra fun hne => by
    have hrg (a : Fin d) : (∃ t, I₀ t = a) ↔ ∃ t, J t = a := by
      let P : Matrix (Fin d) (Fin d) k := Matrix.diagonal fun b => if b = a then 0 else 1
      have hP (f : (Fin r → Fin d) → k) (K) :
          matTensorAct P f K = (∏ t, if K t = a then (0 : k) else 1) * f K :=
        (sum_single_univ K fun L h => mul_eq_zero_of_left (let ⟨t, ht⟩ := Function.ne_iff.mp h.symm
          Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)) _).trans
          (by simp [P])
      have hc := glComm_mat S P I₀ J
      rw [(funext fun K => by rw [hP]; by_cases h : K = I₀ <;> simp [h] :
        matTensorAct P (Pi.single I₀ 1) = (∏ t, if I₀ t = a then (0 : k) else 1) • Pi.single I₀ 1),
        map_smul, Pi.smul_apply, smul_eq_mul, hP] at hc
      simpa [Finset.prod_eq_zero_iff] using congrArg (· = 0) (mul_right_cancel₀ hne hc)
    choose τ hτ using fun s => (hrg (J s)).mpr ⟨s, rfl⟩
    have hs : Function.Surjective τ := fun t =>
      let ⟨s, h⟩ := (hrg (I₀ t)).mp ⟨t, rfl⟩; ⟨s, hI₀ ((hτ s).trans h)⟩
    let σ := (Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩).symm
    refine hne ((funext fun s => (hτ s).symm : J = I₀ ∘ σ.symm) ▸ sub_eq_zero.mpr ?_)
    change T.1 (Pi.single I₀ 1) (I₀ ∘ σ.symm) = (Φ x).1 (Pi.single I₀ 1) (I₀ ∘ σ.symm)
    rw [hΦ, permLift_eval hrd x σ]
    simp only [x, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      permRepr_single]; simp
  change S.1 = 0; refine lin_eq_zero_of_single fun I => funext fun J => ?_
  let A : Matrix (Fin d) (Fin d) k := fun a b => if ∃ t, I₀ t = b ∧ I t = a then 1 else 0
  have hAI : matTensorAct A (Pi.single I₀ 1) = Pi.single I 1 := funext fun K => by
    rw [matTensorAct, linOfMat_single, Pi.single_apply, ← prod_single_eq I K]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [A]; by_cases h : K t = I t
    · rw [if_pos ⟨t, rfl, h.symm⟩, h, Pi.single_eq_same]
    · rw [if_neg fun ⟨s, hs, ha⟩ => h (ha.symm.trans (congrArg I (hI₀ hs))), Pi.single_eq_of_ne h]
  simpa [hAI, hS0] using glComm_mat S A I₀ J

private lemma mem_comm_linOfMat {k : Type u} {α : Type v} {ι : Type w} [CommRing k] [Fintype α]
    [DecidableEq α] (A : ι → α → α → k) (F : Module.End k (α → k)) :
    F ∈ commSubalg (fun g => linOfMat (A g)) ↔ ∀ g x y,
      (∑ z, F (Pi.single z 1) x * A g z y) = ∑ z, A g x z * F (Pi.single y 1) z := by
  have hlhs (g x y) : F (linOfMat (A g) (Pi.single y 1)) x = ∑ z, F (Pi.single z 1) x * A g z y :=
    by conv_lhs => rw [fun_eq_sum_single (linOfMat (A g) (Pi.single y 1))]
       simp [map_sum, map_smul, Finset.sum_apply, linOfMat_single, mul_comm]
  refine ⟨fun hF g x y => (hlhs g x y).symm.trans
      (congrFun (LinearMap.congr_fun (hF g) (Pi.single y 1)) x),
    fun h g => LinearMap.ext fun f => funext fun x => ?_⟩
  conv_lhs => rw [fun_eq_sum_single f]
  conv_rhs => rw [fun_eq_sum_single f]
  simp only [LinearMap.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => congrArg (f y * ·) ((hlhs g x y).trans (h g x y))

private def matMixedAct {k : Type u} [CommRing k] {d r : ℕ} (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    Module.End k (((Fin r → Fin d) × Fin d) → k) :=
  linOfMat fun p q => (∏ t, g.val (p.1 t) (q.1 t)) * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) q.2 p.2

private abbrev GLMixedComm (k : Type u) [CommRing k] (d r : ℕ) :=
  @commSubalg k (((Fin r → Fin d) × Fin d) → k) (Matrix (Fin d) (Fin d) k)ˣ _ _ _
    (matMixedAct (k := k) (d := d) (r := r))

private lemma glMixedComm_finrank_le (k : Type u) [Field k] [CharZero k] {d r : ℕ}
    (hd : r + 1 ≤ d) : Module.finrank k (GLMixedComm k d r) ≤ (r + 1).factorial := by
  let sn : (Fin r → Fin d) × Fin d ≃ (Fin (r + 1) → Fin d) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin d)
  let pt : GLMixedComm k d r →ₗ[k] GLComm k d (r + 1) :=
    { toFun := fun F => ⟨linOfMat fun P Q =>
        F.1 (Pi.single ((sn.symm Q).1, (sn.symm P).2) 1) ((sn.symm P).1, (sn.symm Q).2),
        (mem_comm_linOfMat (fun (g : (Matrix (Fin d) (Fin d) k)ˣ) (P Q : Fin (r + 1) → Fin d) =>
          ∏ t, g.val (P t) (Q t)) _).mpr fun g P Q => by
          obtain ⟨⟨I, v⟩, rfl⟩ := sn.surjective P; obtain ⟨⟨J, u⟩, rfl⟩ := sn.surjective Q
          let M (p q) := F.1 (Pi.single q 1) p
          let pr (A B : Fin r → Fin d) := ∏ t, g.1 (A t) (B t)
          let X : Matrix (Fin d) (Fin d) k := fun a c => ∑ K, M (I, a) (K, c) * pr K J
          let Y : Matrix (Fin d) (Fin d) k := fun c b => ∑ K, pr I K * M (K, c) (J, b)
          let gt : Matrix (Fin d) (Fin d) k := g.1.transpose
          let git : Matrix (Fin d) (Fin d) k := (↑g⁻¹ : Matrix (Fin d) (Fin d) k).transpose
          have hxy : X * git = git * Y := Matrix.ext fun a b => by
            have hf := (mem_comm_linOfMat _ F.1).mp F.2 g (I, a) (J, b)
            simp only [Fintype.sum_prod_type] at hf
            rw [Matrix.mul_apply, Matrix.mul_apply]
            simp only [X, Y, git, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm, Eq.comm, Finset.sum_comm, Eq.comm]
            simpa only [pr, mul_assoc, mul_left_comm ((↑g⁻¹ : Matrix (Fin d) (Fin d) k) _ a)]
              using hf
          have h1 : gt * git = 1 := by
            rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
          have h2 : git * gt = 1 := by
            rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
          have hyx : (gt * X) u v = (Y * gt) u v := congrFun (congrFun (by
            rw [← Matrix.mul_one (gt * X), ← h2, ← Matrix.mul_assoc, Matrix.mul_assoc gt X, hxy,
              ← Matrix.mul_assoc, h1, Matrix.one_mul] : gt * X = Y * gt) u) v
          rw [Matrix.mul_apply, Matrix.mul_apply] at hyx
          simp only [X, Y, gt, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum] at hyx
          rw [Finset.sum_comm, Eq.comm, Finset.sum_comm, Eq.comm] at hyx
          simp only [linOfMat_single, ← sn.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
            (fun A B a b => by simp [sn, pr, Fin.prod_univ_castSucc] :
              ∀ A B a b, (∏ t, g.1 (sn (A, a) t) (sn (B, b) t)) = pr A B * g.1 a b)]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring).trans
            (hyx.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))⟩
      map_add' := fun _ _ => Subtype.ext (by ext; simp [linOfMat, add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by ext; simp [linOfMat, mul_assoc, ← Finset.mul_sum]) }
  refine (LinearMap.finrank_le_finrank_of_injective (fun F G (h : pt F = pt G) => Subtype.ext
    (Module.Basis.ext (Pi.basisFun k _) fun q => funext fun p => by
      simpa [pt, linOfMat_single, Pi.basisFun_apply] using congrFun (LinearMap.congr_fun
        (congrArg Subtype.val h) (Pi.single (sn (q.1, p.2)) 1)) (sn (p.1, q.2))))).trans_eq ?_
  rw [← (glSchurWeyl k hd).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis _ k), Fintype.card_perm, Fintype.card_fin]

private lemma gramMat_inv (k : Type u) [Field k] [CharZero k] {d m : ℕ} (hd : m + 2 ≤ d)
    (πij : ∀ i j : Fin (m + 1), i ≠ j → Equiv.Perm (Fin m)) :
    let gMat : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
      fun i j => if h : i = j then (d : k) • 1 else MonoidAlgebra.single (πij i j h) 1
    ∃ hMat, gMat * hMat = 1 ∧ hMat * gMat = 1 := by
  let gQ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra ℚ (Equiv.Perm (Fin m))) :=
    fun i j => if h : i = j then (d : ℚ) • 1 else MonoidAlgebra.single (πij i j h) 1
  have hinj : Function.Injective (LinearMap.mulLeft ℚ gQ) :=
    (injective_iff_map_eq_zero _).mpr fun X hX => by_contra fun hne => by
      let bS := MonoidAlgebra.basis (Equiv.Perm (Fin m)) ℚ
      obtain ⟨⟨i₀, l₀, τ₀⟩, _, hmax⟩ := Finset.univ.exists_max_image
        (fun p : Fin _ × Fin _ × _ => |bS.repr (X p.1 p.2.1) p.2.2|) ⟨(0, 0, 1), by simp⟩
      have hpos : 0 < |bS.repr (X i₀ l₀) τ₀| := by_contra fun h => hne <| Matrix.ext fun i l =>
        bS.repr.injective <| Finsupp.ext fun τ => abs_eq_zero.mp <| le_antisymm
          ((hmax (i, l, τ) (Finset.mem_univ _)).trans (not_lt.mp h)) (abs_nonneg _)
      have hrow : (d : ℚ) * bS.repr (X i₀ l₀) τ₀ =
          -∑ j ∈ Finset.univ.erase i₀, bS.repr (gQ i₀ j * X j l₀) τ₀ :=
        eq_neg_of_add_eq_zero_left <| by
          rw [← (by simp [gQ] : bS.repr (gQ i₀ i₀ * X i₀ l₀) τ₀ = d * bS.repr (X i₀ l₀) τ₀),
            Finset.add_sum_erase _ (fun j => bS.repr (gQ i₀ j * X j l₀) τ₀) (Finset.mem_univ i₀)]
          simpa [Matrix.mul_apply, map_sum, Finsupp.finsetSum_apply] using
            congrArg (fun Y => bS.repr (Y i₀ l₀) τ₀) hX
      have hs (π w) : bS.repr (MonoidAlgebra.single π 1 * w) τ₀ = bS.repr w (π⁻¹ * τ₀) := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [mul_add, h1, h2]
        | single σ c =>
          rw [(by simp : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ 1),
            Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, map_smul, map_smul,
            Finsupp.smul_apply, Finsupp.smul_apply, permRepr_single, permRepr_single]
          exact congrArg (c • ·) (if_congr ⟨fun h => by rw [← h, inv_mul_cancel_left],
            fun h => by rw [h, mul_inv_cancel_left]⟩ rfl rfl)
      have hbd : (d : ℚ) * |bS.repr (X i₀ l₀) τ₀| ≤ m * |bS.repr (X i₀ l₀) τ₀| := by
        rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) d), ← abs_mul, hrow, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
          (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
        simpa [gQ, dif_neg (Finset.ne_of_mem_erase hj).symm, hs] using hmax (j, l₀, _) (by simp)
      have : (m : ℚ) + 2 ≤ d := by exact_mod_cast hd
      nlinarith
  obtain ⟨hQ, hGH⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  change gQ * hQ = 1 at hGH
  have hHG : hQ * gQ = 1 := sub_eq_zero.mp <| hinj <| by
    change gQ * (hQ * gQ - 1) = gQ * 0
    rw [mul_sub, ← Matrix.mul_assoc, hGH, Matrix.one_mul, Matrix.mul_one, sub_self, mul_zero]
  let qk := (MonoidAlgebra.lift ℚ _ _ (MonoidAlgebra.of k (Equiv.Perm (Fin m)))).toRingHom
  intro gMat
  have hgk : qk.mapMatrix gQ = gMat := Matrix.ext fun i j => by
    change qk (gQ i j) = _; by_cases h : i = j <;> simp [qk, gQ, gMat, h, Nat.cast_smul_eq_nsmul]
  exact ⟨qk.mapMatrix hQ, by rw [← hgk, ← map_mul, hGH, map_one],
    by rw [← hgk, ← map_mul, hHG, map_one]⟩

private noncomputable def succAbovePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    Equiv.Perm (Fin m) :=
  have h (t) := Fin.exists_succAbove_eq (σ.injective.ne (i.succAbove_ne t))
  Equiv.ofBijective (fun t => (h t).choose) (Finite.injective_iff_bijective.mp fun _ _ e =>
    Fin.succAbove_right_injective <| σ.injective <|
      (h _).choose_spec.symm.trans ((congrArg _ e).trans (h _).choose_spec))

private lemma succAbovePerm_spec {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (t : Fin m) : (σ i).succAbove (succAbovePerm σ i t) = σ (i.succAbove t) :=
  (Fin.exists_succAbove_eq (σ.injective.ne (i.succAbove_ne t))).choose_spec

private def mixedContract {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1)) :
    (((Fin (m + 1) → Fin d) × Fin d) → k) →ₗ[k] ((Fin m → Fin d) → k) where
  toFun f I := ∑ a, f (i.insertNth a I, a)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => by
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]

private def mixedInclude {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1)) :
    ((Fin m → Fin d) → k) →ₗ[k] (((Fin (m + 1) → Fin d) × Fin d) → k) where
  toFun u p := if p.1 i = p.2 then u (p.1 ∘ i.succAbove) else 0
  map_add' _ _ := funext fun _ => by dsimp; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp; split_ifs <;> simp

private lemma mixedContract_equiv {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1))
    (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    mixedContract i ∘ₗ matMixedAct g = matTensorAct g.val ∘ₗ mixedContract (m := m) i :=
  LinearMap.ext fun f => funext fun I => by
    have hinv (b c) : (∑ a, (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a * g.val a c) =
        if b = c then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.inv_val b) c
    simp only [LinearMap.comp_apply, mixedContract, matMixedAct, matTensorAct, linOfMat,
      LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm, ← (i.insertNthEquiv fun _ : Fin (m + 1) => Fin d).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have hb (b) : (∑ a, (∏ t, g.val (i.insertNth (α := fun _ => Fin d) a I t)
        (i.insertNth (α := fun _ => Fin d) c K t)) * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a *
        f (i.insertNth c K, b)) =
        if b = c then (∏ t, g.val (I t) (K t)) * f (i.insertNth c K, b) else 0 := by
      trans (∏ t, g.val (I t) (K t)) * f (i.insertNth c K, b) *
        ∑ a, (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a * g.val a c
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fin.prod_univ_succAbove _ i]; simp only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]; ring
      · rw [hinv b c]; split_ifs <;> [exact mul_one _; exact mul_zero _]
    exact (Finset.sum_congr rfl fun b _ => hb b).trans (by simp)

private lemma mixedInclude_equiv {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1))
    (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    mixedInclude i ∘ₗ matTensorAct g.val = matMixedAct g ∘ₗ mixedInclude (m := m) i :=
  LinearMap.ext fun u => funext fun ⟨I, a⟩ => by
    have hinv : (∑ c, g.val (I i) c * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) c a) =
        if I i = a then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.val_inv (I i)) a
    simp only [LinearMap.comp_apply, mixedInclude, matMixedAct, matTensorAct, linOfMat,
      LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
    trans (∑ c, g.val (I i) c * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) c a) *
      ∑ K, (∏ t, g.val (I (i.succAbove t)) (K t)) * u K
    · rw [hinv]; split_ifs <;> [exact (one_mul _).symm; exact (zero_mul _).symm]
    rw [Finset.sum_mul]; symm
    rw [← (i.insertNthEquiv fun _ : Fin (m + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ => ?_
    change (∑ b, (∏ t, g.val (I t) (i.insertNth (α := fun _ => Fin d) c K t)) * _ *
      if i.insertNth (α := fun _ => Fin d) c K i = b then
        u (i.insertNth (α := fun _ => Fin d) c K ∘ i.succAbove) else 0) = _
    simp only [Fin.insertNth_apply_same, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
    rw [(funext fun t => i.insertNth_apply_succAbove (α := fun _ => Fin d) c K t :
      i.insertNth (α := fun _ => Fin d) c K ∘ i.succAbove = K)]; ring

private lemma mixedContract_include_ne {k : Type u} [CommRing k] {d m : ℕ} {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin m), mixedContract i ∘ₗ mixedInclude j = permEnd k d m π := by
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hij.symm
  let π := succAbovePerm (Equiv.swap i j) j
  refine ⟨π, LinearMap.ext fun u => funext fun I => ?_⟩
  have hj (a) : i.insertNth (α := fun _ => Fin d) a I j = I s := by
    rw [← hs, Fin.insertNth_apply_succAbove]
  simp only [LinearMap.comp_apply, mixedContract, mixedInclude, LinearMap.coe_mk, AddHom.coe_mk,
    hj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine congrArg u (funext fun t => ?_)
  have hsp : i.succAbove (π t) = Equiv.swap i j (j.succAbove t) := by
    simpa [π] using succAbovePerm_spec (Equiv.swap i j) j t
  change i.insertNth (α := fun _ => Fin d) (I s) I (j.succAbove t) = I (π t)
  by_cases h : j.succAbove t = i
  · rw [h, Fin.insertNth_apply_same, (Fin.succAbove_right_injective
      (by rw [h, Equiv.swap_apply_left, ← hs] at hsp; exact hsp) : π t = s)]
  · have he : i.succAbove (π t) = j.succAbove t := by
      simpa [Equiv.swap_apply_of_ne_of_ne h (j.succAbove_ne t)] using hsp
    rw [← he, Fin.insertNth_apply_succAbove]

private def mixedPermAct (k : Type u) [Field k] (d m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* GLMixedComm k d (m + 1) where
  toFun σ := ⟨{ toFun := fun f p => f (p.1 ∘ σ, p.2), map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun f => funext fun ⟨I, a⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, matMixedAct, linOfMat,
        Fintype.sum_prod_type]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun J =>
        Finset.sum_congr rfl fun b _ => ?_
      change (∏ t, g.val (I (σ t)) (J t)) * _ * f (J, b) =
        (∏ t, g.val (I t) (J (σ.symm t))) * _ * f (fun t => J (σ.symm (σ t)), b)
      simp only [Equiv.symm_apply_apply]; congr 2
      rw [← Equiv.prod_comp σ fun t => g.val (I t) (J (σ.symm t))]; simp⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl

private lemma mixedPerm_intertwine {k : Type u} [Field k] {d m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    (∀ l f, mixedContract l ((mixedPermAct k d m σ).1 f) =
      permEnd k d m (succAbovePerm σ (σ.symm l)) (mixedContract (σ.symm l) f)) ∧
    (∀ j v, (mixedPermAct k d m σ).1 (mixedInclude j v) =
      mixedInclude (σ j) (permEnd k d m (succAbovePerm σ j) v)) :=
  ⟨fun l f => funext fun I => by
      change (∑ a : Fin d, _) = ∑ a : Fin d, _
      exact Finset.sum_congr rfl fun a _ => congrArg (fun z => f (z, a)) <| funext fun s => by
        change l.insertNth (α := fun _ => Fin d) a I (σ s) =
          (σ.symm l).insertNth (α := fun _ => Fin d) a (I ∘ succAbovePerm σ (σ.symm l)) s
        by_cases hs : s = σ.symm l
        · subst hs; simp
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
          simp [← (by simpa using succAbovePerm_spec σ (σ.symm l) t :
            l.succAbove (succAbovePerm σ (σ.symm l) t) = σ ((σ.symm l).succAbove t))],
   fun j v => funext fun ⟨I, a⟩ => by
      change (if I (σ j) = a then v fun t => I (σ (j.succAbove t)) else 0) =
        if I (σ j) = a then v fun t => I ((σ j).succAbove (succAbovePerm σ j t)) else 0
      simp_rw [succAbovePerm_spec]⟩

private noncomputable def glMixedFinish (k : Type u) [Field k] [CharZero k] {d m : ℕ}
    (hd : m + 2 ≤ d) (Eop : Fin (m + 1) → Fin (m + 1) →
      MonoidAlgebra k (Equiv.Perm (Fin m)) →ₗ[k] GLMixedComm k d (m + 1))
    (hker : ∀ f, (∀ l, mixedContract (m := m) l f = 0) → ∀ i j x, (Eop i j x).1 f = 0)
    (hprj : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) _, (∑ i, ∑ j, (Eop i j (M i j)).1) = 0 →
      ∀ i j, MonoidAlgebra.lift k _ _ (permEnd k d m) (M i j) = 0)
    (hEm : ∀ i j i' j' x y, Eop i j x * Eop i' j' y = if j = i' then Eop i j' (x * y) else 0)
    (hec : ∀ u, (∑ i, Eop i i 1) * MonoidAlgebra.lift k _ _ (mixedPermAct k d m) u =
      MonoidAlgebra.lift k _ _ (mixedPermAct k d m) u * ∑ i, Eop i i 1) :
    (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) ≃ₐ[k]
      GLMixedComm k d (m + 1) := by
  let _ : Ring (GLMixedComm k d (m + 1)) := Subalgebra.toRing _
  let ρ1 := MonoidAlgebra.lift k _ _ (mixedPermAct k d m)
  let φ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) _) := ∑ i, ∑ j, Eop i j (M i j)
  let e1 := ∑ i, Eop i i 1
  have he0c (u) : (1 - e1) * ρ1 u = ρ1 u * (1 - e1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hec]
  have h2L (M) : (1 - e1) * φ M = 0 := by simp [φ, e1, sub_mul, Finset.mul_sum, Finset.sum_mul, hEm]
  have h2R (M) : φ M * (1 - e1) = 0 := by
    simp only [φ, e1, mul_sub, mul_one, Finset.mul_sum, Finset.sum_mul, hEm, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rw [Finset.sum_comm, sub_self]
  have hes : φ 1 = e1 := by simp [φ, e1, Matrix.one_apply, apply_ite (Eop _ _)]
  let Ψ : (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) →ₐ[k]
      GLMixedComm k d (m + 1) :=
    { toFun := fun p => (1 - e1) * ρ1 p.1 + φ p.2
      map_one' := by simp [hes], map_zero' := by simp [φ, Matrix.zero_apply]
      map_add' := fun _ _ => by simp [φ, mul_add, Finset.sum_add_distrib]; abel
      map_mul' := fun p q => by
        have he1 : e1 * e1 = e1 := by simp [e1, Finset.sum_mul, Finset.mul_sum, hEm]
        have h4 : φ p.2 * φ q.2 = φ (p.2 * q.2) := by
          simp_rw [φ, Finset.sum_mul, Finset.mul_sum, hEm, Matrix.mul_apply, map_sum]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ =>
            Finset.sum_comm).trans (Finset.sum_comm.trans (by simp))
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, he0c p.1, mul_assoc (ρ1 p.1), h2L,
          ← mul_assoc (φ _), h2R, mul_zero, zero_mul, add_zero, zero_add, h4]
        rw [← mul_assoc (1 - e1), (by rw [mul_sub, mul_one, sub_mul, one_mul, he1, sub_self,
          sub_zero] : (1 - e1) * (1 - e1) = 1 - e1), ← mul_assoc, ← he0c, mul_assoc, ← map_mul]
      commutes' := fun _ => by
        simp [φ, Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum, hes, ← smul_add] }
  have hinj : Function.Injective Ψ.toLinearMap := (injective_iff_map_eq_zero _).mpr fun ⟨u, M⟩ h0 =>
    by
      let I₀ : Fin (m + 1) → Fin d := Fin.castLE (by omega)
      let v₀ : ((Fin (m + 1) → Fin d) × Fin d) → k := Pi.single (I₀, ⟨m + 1, hd⟩) 1
      have hcu (w l) : mixedContract (m := m) l ((ρ1 w).1 v₀) = 0 := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [h1, h2]
        | single τ c =>
          rw [MonoidAlgebra.lift_single, Subalgebra.coe_smul, LinearMap.smul_apply, map_smul]
          refine smul_eq_zero_of_right c (funext fun I => Finset.sum_eq_zero (s := Finset.univ)
            fun a _ => (Pi.single_eq_of_ne (fun h => by
              have h1 := congrArg Fin.val (congrFun (Prod.mk.inj h).1 (τ.symm l))
              have h2 : a = ⟨m + 1, hd⟩ := (Prod.mk.inj h).2
              simp [Fin.insertNth_apply_same, h2, I₀] at h1; omega) 1 :
              v₀ (l.insertNth a I ∘ τ, a) = 0))
      have hev (w σ) : (ρ1 w).1 v₀ (I₀ ∘ σ.symm, ⟨m + 1, hd⟩) =
          (MonoidAlgebra.basis _ k).repr w σ := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [h1, h2]
        | single τ c =>
          rw [MonoidAlgebra.lift_single, Subalgebra.coe_smul, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, (by simp : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ 1),
            map_smul, Finsupp.smul_apply, smul_eq_mul, permRepr_single]
          exact congrArg (c * ·) (by
            dsimp only [mixedPermAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, v₀]
            rw [Pi.single_apply]; exact if_congr ⟨fun h => Equiv.ext fun t => by
              simpa using congrArg σ (Fin.castLE_injective _ (congrFun (Prod.mk.inj h).1 t)),
              fun h => by subst h; exact Prod.ext (funext fun t =>
                congrArg I₀ (τ.symm_apply_apply t)) rfl⟩ rfl rfl)
      have hu0 : u = 0 := (MonoidAlgebra.basis _ k).repr.injective <| Finsupp.ext fun σ => by
        have h1 : ((ρ1 u).1 v₀ - e1.1 ((ρ1 u).1 v₀) + (φ M).1 v₀) (I₀ ∘ σ.symm, ⟨m + 1, hd⟩) = 0 :=
          by simpa [Ψ, sub_mul] using congrFun (LinearMap.congr_fun (congrArg Subtype.val h0) v₀) _
        have hc0 (l) : mixedContract (m := m) l v₀ = 0 := by simpa using hcu 1 l
        simpa only [e1, φ, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, hker _ hc0,
          hker _ (hcu u), Finset.sum_const_zero, sub_zero, add_zero, hev, map_zero,
          Finsupp.zero_apply] using h1
      subst hu0; refine Prod.ext rfl (Matrix.ext fun i j =>
        (MonoidAlgebra.basis _ k).repr.injective <| Finsupp.ext fun π => ?_)
      have hM : (∑ i', ∑ j', (Eop i' j' (M i' j')).1) = 0 := by
        simpa [Ψ, φ, AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val h0
      simpa [← permLift_eval (by omega : m ≤ d) (M i j) π] using
        congrFun (LinearMap.congr_fun (hprj M hM i j) _) (Fin.castLE (by omega) ∘ π.symm)
  exact AlgEquiv.ofBijective Ψ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <|
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) <|
      (glMixedComm_finrank_le k hd).trans_eq <| Eq.symm <| by
        rw [Module.finrank_prod, Module.finrank_matrix]
        simp_rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis _ k), Fintype.card_perm,
          Fintype.card_fin]
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring).mp hinj⟩

private noncomputable def glMixedSchurWeyl (k : Type u) [Field k] [CharZero k] {d m : ℕ}
    (hd : m + 2 ≤ d) :
    (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) ≃ₐ[k]
      GLMixedComm k d (m + 1) := by
  let cOp := mixedContract (k := k) (d := d) (m := m)
  let iOp := mixedInclude (k := k) (d := d) (m := m)
  let πij (i j : Fin (m + 1)) (h : i ≠ j) := (mixedContract_include_ne (k := k) (d := d) h).choose
  let gMat : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
    fun i j => if h : i = j then (d : k) • 1 else MonoidAlgebra.single (πij i j h) 1
  have hinv := gramMat_inv k hd πij; let hMat := hinv.choose; obtain ⟨hGH, hHG⟩ := hinv.choose_spec
  let ρm := MonoidAlgebra.lift k (Module.End k ((Fin m → Fin d) → k)) _ (permEnd k d m)
  have hci (i j u) : cOp i (iOp j u) = ρm (gMat i j) u :=
    if h : i = j then by subst h; ext; simp [gMat, cOp, iOp, mixedContract, mixedInclude]
    else by simpa [gMat, dif_neg h, ρm] using
      LinearMap.congr_fun (mixedContract_include_ne (k := k) (d := d) h).choose_spec u
  have hρm (x) (g : (Matrix (Fin d) (Fin d) k)ˣ) (u) :
      ρm x (matTensorAct g.val u) = matTensorAct g.val (ρm x u) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp [h1, h2]
    | single σ c =>
      simpa [ρm] using congrArg (c • ·) (LinearMap.congr_fun (permEnd_comm σ g.val) u)
  let jOp (j) := ∑ l, ρm (hMat j l) ∘ₗ cOp l
  have hji (j i u) : jOp j (iOp i u) = if j = i then u else 0 :=
    (by simp [jOp, Matrix.mul_apply, map_sum, LinearMap.sum_apply, hci] :
      _ = ρm ((hMat * gMat) j i) u).trans (by rw [hHG, Matrix.one_apply]; split_ifs <;> simp)
  let Eop (i j : Fin (m + 1)) :
      MonoidAlgebra k (Equiv.Perm (Fin m)) →ₗ[k] GLMixedComm k d (m + 1) :=
    { toFun := fun x => ⟨iOp i ∘ₗ ρm x ∘ₗ jOp j, fun g => LinearMap.ext fun f => by
        have hj : jOp j (matMixedAct g f) = matTensorAct g.val (jOp j f) := by
          simp only [jOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
          exact Finset.sum_congr rfl fun l _ => (congrArg _
            (LinearMap.congr_fun (mixedContract_equiv l g) f)).trans (hρm _ g _)
        simpa only [LinearMap.comp_apply, hj, hρm] using
          LinearMap.congr_fun (mixedInclude_equiv i g) (ρm x (jOp j f))⟩
      map_add' := fun _ _ => Subtype.ext (by ext; simp)
      map_smul' := fun _ _ => Subtype.ext (by ext; simp) }
  let e1 := ∑ i, Eop i i 1
  have he1 (f) : e1.1 f = ∑ j, iOp j (jOp j f) := by
    simp [e1, Eop, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  have he1_c (i f) : cOp i (e1.1 f) = cOp i f := by
    simp only [he1, jOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]; rw [Finset.sum_comm]
    have hl (l) : (∑ j, cOp i (iOp j (ρm (hMat j l) (cOp l f)))) =
        if i = l then cOp l f else 0 :=
      (by simp [Matrix.mul_apply, map_sum, LinearMap.sum_apply, hci] :
        _ = ρm ((gMat * hMat) i l) (cOp l f)).trans
        (by rw [hGH, Matrix.one_apply]; split_ifs <;> simp)
    exact (Finset.sum_congr rfl fun l _ => hl l).trans (by simp)
  have he1_i (i u) : e1.1 (iOp i u) = iOp i u := by
    simp only [he1, hji, apply_ite (iOp _), map_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  refine glMixedFinish k hd Eop (fun _ hf _ _ _ => by simp [Eop, jOp, cOp, hf])
    (fun M hM i₀ j₀ => LinearMap.ext fun v => by
      simpa only [Eop, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
        map_sum, hji, apply_ite (iOp _), apply_ite (jOp _), apply_ite (ρm _), map_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.zero_apply]
        using (by simp [hM] : jOp i₀ ((∑ i, ∑ j, (Eop i j (M i j)).1) (iOp j₀ v)) = 0))
    (fun _ _ _ _ _ _ => Subtype.ext <| LinearMap.ext fun _ => by
      simp only [Subalgebra.coe_mul, Eop, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
        LinearMap.comp_apply, hji, map_mul]; split_ifs <;> simp)
    fun u => by
      change e1 * _ = _ * e1
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h1 h2 => simp [mul_add, add_mul, h1, h2]
      | single σ c =>
        simp only [MonoidAlgebra.lift_single, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        refine congrArg (c • ·) (Subtype.ext <| LinearMap.ext fun f => ?_)
        obtain ⟨h1, h2⟩ := mixedPerm_intertwine (k := k) (d := d) σ
        have hA : e1.1 ((mixedPermAct k d m σ).1 (e1.1 f)) = e1.1 ((mixedPermAct k d m σ).1 f) := by
          simp only [he1 ((mixedPermAct k d m σ).1 _), jOp, LinearMap.sum_apply,
            LinearMap.comp_apply, cOp, h1, he1_c]
        exact hA.symm.trans (by
          change _ = (mixedPermAct k d m σ).1 (e1.1 f)
          rw [he1 f]; simp only [map_sum, iOp, h2, he1_i])

private noncomputable def mixedAlgEquivBicross (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (m : ℕ) (hV : m + 2 ≤ Module.finrank k V) :
    commSubalg (fun g : V ≃ₗ[k] V =>
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin (m + 1) => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap)) ≃ₐ[k]
    SymBicross k m := by
  let bV := Module.finBasis k V; let eV := bV.equivFun
  let eR : Module.Dual k V ≃ₗ[k] (Fin (Module.finrank k V) → k) :=
    { toFun := fun φ a => φ (bV a), invFun := fun u => ∑ a, u a • bV.coord a
      left_inv := fun _ => bV.ext fun _ => by simp
      right_inv := fun _ => funext fun _ => by simp [Finsupp.single_apply]
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eM := (TensorProduct.congr (piTensorBasisEquiv eV (m + 1)) eR).trans (tensorFunEquiv k _ _)
  have htw (g : V ≃ₗ[k] V) (mu : (Matrix (Fin (Module.finrank k V)) (Fin _) k)ˣ)
      (hg : eV.toLinearMap ∘ₗ g.toLinearMap = mu.val.mulVecLin ∘ₗ eV.toLinearMap)
      (hgi : eV.toLinearMap ∘ₗ g.symm.toLinearMap =
        (↑mu⁻¹ : Matrix _ _ k).mulVecLin ∘ₗ eV.toLinearMap) (z) :
      eM (TensorProduct.map (PiTensorProduct.map fun _ => g.toLinearMap)
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) z) = matMixedAct mu (eM z) :=
    TensorProduct.inductionOn z (fun x φ => funext fun ⟨I, a⟩ => by
      have hv : g.symm (bV a) = ∑ b, (↑mu⁻¹ : Matrix _ _ k) b a • bV b := eV.injective <|
        funext fun c => by
          simpa [eV, Matrix.mulVec, dotProduct, Finsupp.single_apply] using
            congrFun (LinearMap.congr_fun hgi (bV a)) c
      change piTensorBasisEquiv eV (m + 1) _ I * φ (g.symm (bV a)) = _
      rw [piTensorBasisEquiv_map eV g.toLinearMap mu.val hg, hv, map_sum]
      simp only [map_smul, smul_eq_mul, matTensorAct, matMixedAct, linOfMat, LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun b _ => by
        change _ * _ * ((↑mu⁻¹ : Matrix (Fin _) (Fin _) k) b a * _) =
          _ * _ * (piTensorBasisEquiv eV (m + 1) x J * φ (bV b)); ring)
      fun _ _ h1 h2 => by simp only [map_add, h1, h2]
  refine (commSubalgCongr (α₂ := matMixedAct) eM (fun mu => ?_) fun g => ?_).trans
    ((glMixedSchurWeyl k hV).symm.trans (symBicrossOrbitEquiv k m).symm)
  · let gE : (Fin _ → k) ≃ₗ[k] (Fin _ → k) := LinearEquiv.ofLinearMap mu.val.mulVecLin
      (↑mu⁻¹ : Matrix _ _ k).mulVecLin (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec])
    exact ⟨eV.trans (gE.trans eV.symm), htw _ mu (LinearMap.ext fun _ => eV.apply_symm_apply _)
      (LinearMap.ext fun _ => eV.apply_symm_apply _)⟩
  · have ha (f : V →ₗ[k] V) :
        eV.toLinearMap ∘ₗ f = (LinearMap.toMatrix bV bV f).mulVecLin ∘ₗ eV.toLinearMap :=
      LinearMap.ext fun v => (LinearMap.toMatrix_mulVec_repr bV bV f v).symm
    exact ⟨⟨LinearMap.toMatrix bV bV g.toLinearMap, LinearMap.toMatrix bV bV g.symm.toLinearMap,
      by rw [← LinearMap.toMatrix_comp, g.comp_symm, LinearMap.toMatrix_id],
      by rw [← LinearMap.toMatrix_comp, g.symm_comp, LinearMap.toMatrix_id]⟩,
      htw g _ (ha _) (ha _)⟩

private def subalgCommEquiv {k : Type u} {W : Type v} {ι : Type w} [CommRing k]
    [AddCommGroup W] [Module k W] {p : ι → Prop} (ρ : ι → Module.End k W)
    (S : Subalgebra k (Module.End k W))
    (hS : ∀ f : Module.End k W, f ∈ S ↔ ∀ g : ι, p g → f ∘ₗ ρ g = ρ g ∘ₗ f) :
    S ≃ₐ[k] commSubalg (fun g : {g : ι // p g} => ρ g.1) where
  toFun x := ⟨x.1, fun ⟨g, hg⟩ => (hS x.1).mp x.2 g hg⟩
  invFun x := ⟨x.1, (hS x.1).mpr fun g hg => x.2 ⟨g, hg⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

private lemma maHomExt {K : Type u} {G : Type v} {R : Type w} [CommSemiring K] [Monoid G]
    [Semiring R] [Algebra K R] {f g : MonoidAlgebra K G →ₐ[K] R}
    (h : ∀ x, f (MonoidAlgebra.single x 1) = g (MonoidAlgebra.single x 1)) : f = g :=
  AlgHom.ext fun y => y.induction_linear (by simp) (fun _ _ a b => by simp [a, b]) fun x c => by
    rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul, map_smul, h]

private noncomputable def maBaseChange (k : Type u) (K : Type w) [CommSemiring k] [CommSemiring K]
    [Algebra k K] (G : Type v) [Monoid G] : K ⊗[k] MonoidAlgebra k G ≃ₐ[K] MonoidAlgebra K G := by
  open MonoidAlgebra in
  let _ : Algebra k (MonoidAlgebra K G) := ((algebraMap K _).comp (algebraMap k K)).toAlgebra'
    fun r => Algebra.commutes (algebraMap k K r)
  have _ : IsScalarTower k K (MonoidAlgebra K G) := IsScalarTower.of_algebraMap_eq' rfl
  let fk : MonoidAlgebra k G →ₐ[k] MonoidAlgebra K G := lift k _ G (of K G)
  let fwd := Algebra.TensorProduct.lift (Algebra.ofId K _) fk fun _ _ => Algebra.commutes _ _
  let bwd : MonoidAlgebra K G →ₐ[K] K ⊗[k] MonoidAlgebra k G :=
    lift K _ G (Algebra.TensorProduct.includeRight.toMonoidHom.comp (of k G))
  have hf (g) : fwd (1 ⊗ₜ[k] single g 1) = single g 1 := (one_mul (fk _)).trans
    ((lift_single _ g 1).trans (by rw [Algebra.smul_def, map_one, one_mul]; rfl))
  have hb (g) : bwd (single g 1) = 1 ⊗ₜ[k] single g 1 := (lift_single _ g 1).trans (one_smul K _)
  exact AlgEquiv.ofAlgHom fwd bwd (maHomExt fun g => by simp [hb, hf])
    (Algebra.TensorProduct.ext (AlgHom.ext fun c => by
        change bwd (Algebra.ofId K _ c * fk 1) = c ⊗ₜ[k] 1
        rw [map_one, mul_one, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul,
          map_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
      (maHomExt fun g => by change bwd (fwd (1 ⊗ₜ[k] single g 1)) = 1 ⊗ₜ[k] _; rw [hf, hb]))

private lemma finAbCharCard (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    {Q : Type v} [CommGroup Q] [Finite Q] : Nat.card (Q →* Kˣ) = Nat.card Q := by
  open Polynomial in
  obtain ⟨ι, _, p, hp, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  let _ := Classical.decEq ι; let _ := Classical.decEq K; let G i := Multiplicative (ZMod (p i))
  rw [Nat.card_congr (e.monoidHomCongrLeft.trans (Pi.monoidHomMulEquiv G Kˣ)).toEquiv,
    Nat.card_congr e.toEquiv, Nat.card_pi, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have _ : NeZero (p i) := ⟨by have := hp i; omega⟩
  have hc : Nat.card (G i) = p i :=
    (Nat.card_congr (Multiplicative.toAdd (α := ZMod (p i)))).trans (Nat.card_zmod _)
  obtain ⟨f⟩ := IsCyclic.monoidHom_mulEquiv_rootsOfUnity (G i) Kˣ
  rw [Nat.card_congr (f.trans (rootsOfUnityUnitsMulEquiv K _)).toEquiv, hc,
    Nat.card_congr (rootsOfUnityEquivNthRoots (R := K) (k := p i))]
  let P : K[X] := X ^ p i - C 1
  have hn : (nthRoots (p i) (1 : K)).Nodup := by
    simpa [nthRoots, P] using nodup_roots
      (separable_X_pow_sub_C_unit 1 (IsUnit.mk0 (p i : K) (Nat.cast_ne_zero.mpr (NeZero.ne _))))
  have he : {x // x ∈ nthRoots (p i) (1 : K)} ≃ {x // x ∈ (nthRoots (p i) (1 : K)).toFinset} :=
    Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup hn]
  rw [(by simp [nthRoots, P] : (nthRoots (p i) (1 : K)).card = P.roots.card),
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

private noncomputable def algHomUnits {K : Type u} {R : Type v} {G : Type w} [CommSemiring K]
    [Semiring R] [Algebra K R] [Group G] (π : MonoidAlgebra K G →ₐ[K] R) : G →* Rˣ :=
  (π.toMonoidHom.comp (MonoidAlgebra.of K G)).toHomUnits

private lemma groupAlgCardAb {K : Type u} {A : Type v} {G : Type w} [Field K] [CharZero K]
    [IsAlgClosed K] [Ring A] [Algebra K A] [Module.Finite K A] [Group G]
    (e : A ≃ₐ[K] MonoidAlgebra K G) : Finite G ∧ Nat.card G = Module.finrank K A ∧
      Nat.card (G ⧸ commutator G) = Nat.card (A →ₐ[K] K) := by
  open MonoidAlgebra in
  have _ := Module.Finite.equiv e.toLinearEquiv
  have hf : Finite G := (basis G K).linearIndependent.finite; let _ := Fintype.ofFinite G
  have _ := Finite.of_surjective (Abelianization.of (G := G)) QuotientGroup.mk_surjective
  exact ⟨hf, by rw [e.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis (basis G K),
      Nat.card_eq_fintype_card],
    (finAbCharCard K (Q := Abelianization G)).symm.trans <| Nat.card_congr <|
      Abelianization.lift.symm.trans <| MonoidHom.toHomUnitsMulEquiv.toEquiv.symm.trans <|
        (lift K K G).trans ⟨(·.comp e.toAlgHom), (·.comp e.symm.toAlgHom),
          fun _ => AlgHom.ext fun _ => by simp, fun _ => AlgHom.ext fun _ => by simp⟩⟩

private lemma matCenter {K : Type u} [CommSemiring K] {n : ℕ} [NeZero n]
    {Z : Matrix (Fin n) (Fin n) K} (hZ : ∀ M, Z * M = M * Z) : Z = Z 0 0 • 1 :=
  Matrix.ext fun i j => if h : i = j then by
    subst h; simpa [Matrix.mul_apply, Matrix.single_apply] using
      congrFun (congrFun (hZ (Matrix.single i 0 1)) i) 0
  else by simpa [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h] using
    congrFun (congrFun (hZ (Matrix.single j j 1)) i) j

private lemma notSurjSpan {K : Type u} [Field K] {G : Type v} [Monoid G] {n : ℕ}
    (π : MonoidAlgebra K G →ₐ[K] Matrix (Fin n) (Fin n) K) (hs : Function.Surjective π)
    (S : Finset (Matrix (Fin n) (Fin n) K)) (hc : S.card < n * n)
    (hm : ∀ g, π (MonoidAlgebra.single g 1) ∈ Submodule.span K (S : Set _)) : False := by
  have hle := (Submodule.finrank_mono (s := ⊤) fun M _ => by
    obtain ⟨y, rfl⟩ := hs M; exact y.induction_linear (by simp)
      (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun g c => by
        rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul];
          exact Submodule.smul_mem _ _ (hm g)
    ).trans (finrank_span_finset_le_card S)
  simp [Module.finrank_matrix] at hle; omega

private def prodFstHom {K : Type u} {A : Type v} {B : Type w} {R : Type v'} [CommSemiring K]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] [Semiring R] [Algebra K R]
    (φ : A × B →ₐ[K] R) (h1 : φ (1, 0) = 1) : A →ₐ[K] R where
  toFun u := φ (u, 0)
  map_one' := h1
  map_mul' _ _ := by rw [← map_mul]; exact congrArg φ (Prod.ext rfl (mul_zero 0).symm)
  map_zero' := φ.map_zero
  map_add' _ _ := by rw [← map_add]; exact congrArg φ (Prod.ext rfl (add_zero 0).symm)
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, (Prod.ext rfl (smul_zero c).symm :
    (c • (1 : A), (0 : B)) = c • (1, 0)), map_smul, h1, Algebra.algebraMap_eq_smul_one]

private lemma index2Split {G : Type v} [Group G] (H : Subgroup G) [H.Normal]
    (h2 : Nat.card (G ⧸ H) = 2) : ∃ t, t ∉ H ∧ t * t ∈ H ∧ ∀ g, g ∈ H ∨ t⁻¹ * g ∈ H := by
  obtain ⟨a, ha⟩ := H.index_eq_two_iff.mp h2
  have haH : a ∉ H := fun h => (ha 1).elim (fun f => f.2 H.one_mem) fun f => f.2 (by simpa using h)
  have hxr {b} (hb : b ∉ H) : b * a ∈ H := ((ha b).resolve_right fun f => hb f.1).1
  exact ⟨a, haH, hxr haH, fun g => or_iff_not_imp_left.mpr fun hg => by
    simpa [mul_inv_rev] using inv_mem (hxr (mt inv_mem_iff.mp hg))⟩

private lemma simpleCard60 {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (hH : Nat.card H = 60) (hno5 : ¬∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5)
    (N : Subgroup H) [hNN : N.Normal] : N = ⊥ ∨ N = ⊤ := by
  open Finset Subgroup in
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfp {p k n d : ℕ} [hp : Fact p.Prime] (h : n ≠ 0 ∧ p ^ k = d ∧ d ∣ n ∧ ¬p ^ (k + 1) ∣ n) :
      p ^ n.factorization p = d := h.2.1 ▸ congrArg _ (le_antisymm
    (Nat.lt_succ_iff.mp (not_le.mp (mt (hp.1.pow_dvd_iff_le_factorization h.1).mpr h.2.2.2)))
    ((hp.1.pow_dvd_iff_le_factorization h.1).mp (h.2.1.symm ▸ h.2.2.1)))
  have hfp1 {p n : ℕ} [Fact p.Prime] (h : n ≠ 0 ∧ p ∣ n ∧ ¬p * p ∣ n) : p ^ n.factorization p = p :=
    hfp (k := 1) ⟨h.1, pow_one p, h.2.1, by simpa [pow_succ, pow_one] using h.2.2⟩
  have huniq {M : Type u} [Group M] [Finite M] (p d : ℕ) [Fact p.Prime] (K : Subgroup M)
      [K.Normal] (h1 : Nat.card (Sylow p K) = 1) (hd : p ^ (Nat.card K).factorization p = d) :
      ∃ R : Subgroup M, R.Normal ∧ Nat.card R = d := by
    obtain ⟨Q⟩ : Nonempty (Sylow p K) := inferInstance
    have _ := (Nat.card_eq_one_iff_unique.mp h1).1; have _ := Q.characteristic_of_subsingleton
    exact ⟨Q.toSubgroup.map K.subtype, inferInstance, (Nat.card_congr
      (Q.toSubgroup.equivMapOfInjective _ Subtype.val_injective).toEquiv).symm.trans
        (Q.card_eq_multiplicity.trans hd)⟩
  have hquot (p d : ℕ) [Fact p.Prime] (K : Subgroup H) [K.Normal]
      (h1 : Nat.card (Sylow p (H ⧸ K)) = 1) (hd : p ^ (Nat.card (H ⧸ K)).factorization p = d) :
      ∃ M : Subgroup H, M.Normal ∧ Nat.card M = d * Nat.card K := by
    obtain ⟨Q⟩ : Nonempty (Sylow p (H ⧸ K)) := inferInstance
    have _ := (Nat.card_eq_one_iff_unique.mp h1).1; have _ := Q.normal_of_subsingleton
    let M := Q.toSubgroup.comap (QuotientGroup.mk' K)
    have h1' := Q.toSubgroup.index_comap_of_surjective (QuotientGroup.mk'_surjective K) ▸
      M.card_mul_index
    have h2 := (congrArg (· * Q.toSubgroup.index) (Q.card_eq_multiplicity.trans hd)).symm.trans
      Q.toSubgroup.card_mul_index
    have := K.card_eq_card_quotient_mul_card_subgroup
    exact ⟨M, inferInstance, mul_right_cancel₀
      (fun h : Q.toSubgroup.index = 0 => Nat.card_pos.ne' (by rw [← h2, h, mul_zero]))
      (by nlinarith)⟩
  have hn5 {M : Type u} [Group M] [Finite M] (h : 5 ∣ Nat.card M ∧ Nat.card M ≤ 20) :
      Nat.card (Sylow 5 M) = 1 := by
    obtain ⟨Q⟩ : Nonempty (Sylow 5 M) := inferInstance
    have : Nat.card (Sylow 5 M) % 5 = 1 := card_sylow_modEq_one 5 M
    have : 0 < Nat.card M ∧ 0 < Nat.card (Sylow 5 M) := ⟨Nat.card_pos, Nat.card_pos⟩
    have hcm := Q.toSubgroup.card_mul_index; rw [Q.card_eq_multiplicity, hfp1 (by omega)] at hcm
    have := Nat.le_of_dvd (by omega) Q.card_dvd_index; omega
  have hk5 (K : Subgroup H) (hKN : K.Normal) (h : 5 ∣ Nat.card K ∧ Nat.card K ≤ 20) : False := by
    have _ := hKN; have : 0 < Nat.card K := Nat.card_pos
    obtain ⟨R, hRN, hRc⟩ := huniq 5 5 K (hn5 h) (hfp1 (by omega))
    have h60 : 5 ^ (Nat.card H).factorization 5 = 5 := hH ▸ hfp1 (by norm_num)
    have _ := (Sylow.ofCard R (hRc.trans h60.symm)).unique_of_normal hRN
    exact let ⟨P, hN, hc⟩ := huniq 5 5 H Nat.card_unique h60; hno5 ⟨P, hN, hc⟩
  have hk34 (K : Subgroup H) (hKN : K.Normal) (h : Nat.card K = 3 ∨ Nat.card K = 4) : False := by
    have _ := hKN; have hq := hH ▸ K.card_eq_card_quotient_mul_card_subgroup
    have : 5 ∣ Nat.card (H ⧸ K) ∧ Nat.card (H ⧸ K) ≤ 20 ∧ ¬5 * 5 ∣ Nat.card (H ⧸ K) := by
      rcases h with h | h <;> (rw [h] at hq; omega)
    obtain ⟨M, hN, hc⟩ := hquot 5 5 K (hn5 ⟨this.1, this.2.1⟩) (hfp1 (by omega))
    exact hk5 M hN (by omega)
  have hcnt {M : Type u} [Group M] [Finite M] [Fintype M] [DecidableEq M] (p : ℕ)
      [hp : Fact p.Prime] (hf : p ^ (Nat.card M).factorization p = p) :
      Nat.card (Sylow p M) * (p - 1) ≤ (univ.filter fun g : M => orderOf g = p).card := by
    let _ := Fintype.ofFinite (Sylow p M)
    let _ (Q : Sylow p M) := Classical.decPred (· ∈ Q.toSubgroup)
    have hQ (Q : Sylow p M) : Nat.card Q.toSubgroup = p := Q.card_eq_multiplicity.trans hf
    have ho (Q : Sylow p M) {g} (hg : g ∈ Q.toSubgroup) (h1 : g ≠ 1) : orderOf g = p :=
      (orderOf_coe ⟨g, hg⟩).trans <| (hp.1.eq_one_or_self_of_dvd _
        (by have d := orderOf_dvd_natCard (⟨g, hg⟩ : Q.toSubgroup); rwa [hQ Q] at d)).resolve_left
        fun h => h1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h))
    let S (Q : Sylow p M) := (univ.filter fun g : M => g ∈ Q.toSubgroup).erase 1
    have hS (Q : Sylow p M) : (S Q).card = p - 1 := by
      rw [card_erase_of_mem (by simp [Q.toSubgroup.one_mem]),
        ← Fintype.card_subtype (· ∈ Q.toSubgroup), ← Nat.card_eq_fintype_card];
          exact congrArg (· - 1) (hQ Q)
    have hd : Set.PairwiseDisjoint (↑(univ : Finset (Sylow p M))) S := fun Q₁ _ Q₂ _ hn =>
      disjoint_left.mpr fun g h1 h2 => hn <| Sylow.ext <| by
        simp only [S, mem_erase, mem_filter, mem_univ, true_and] at h1 h2
        have hz (Q : Sylow p M) (m : g ∈ Q.toSubgroup) := eq_of_le_of_card_ge (zpowers_le.mpr m)
          (by rw [Nat.card_zpowers, ho Q m h1.1, hQ Q])
        exact (hz Q₁ h1.2).symm.trans (hz Q₂ h2.2)
    have hle := card_le_card (s := univ.biUnion S) (t := univ.filter fun g : M => orderOf g = p)
      (biUnion_subset.mpr fun Q _ g hg => by
        simp only [S, mem_erase, mem_filter, mem_univ, true_and] at hg ⊢; exact ho Q hg.2 hg.1)
    simpa [card_biUnion hd, hS, Nat.card_eq_fintype_card] using hle
  have h30 {M : Type u} [Group M] [Finite M] (hM : Nat.card M = 30) :
      Nat.card (Sylow 5 M) = 1 ∨ Nat.card (Sylow 3 M) = 1 := by_contra fun hn => by
    let _ := Fintype.ofFinite M; let _ := Classical.decEq M
    obtain ⟨Q3⟩ : Nonempty (Sylow 3 M) := inferInstance
    have h5m : Nat.card (Sylow 5 M) % 5 = 1 := card_sylow_modEq_one 5 M
    have h3m : Nat.card (Sylow 3 M) % 3 = 1 := card_sylow_modEq_one 3 M
    have h3d : Nat.card (Sylow 3 M) ∣ 30 :=
      hM ▸ Q3.card_dvd_index.trans Q3.toSubgroup.index_dvd_card
    have : Nat.card (Sylow 3 M) ≠ 4 ∧ Nat.card (Sylow 3 M) ≠ 7 :=
      by constructor <;> (rintro h; rw [h] at h3d; omega)
    have := hcnt (M := M) 5 (hM ▸ hfp1 (by norm_num)); have := hcnt (M :=
      M) 3 (hM ▸ hfp1 (by norm_num))
    have hu := (card_union_of_disjoint (disjoint_filter.mpr fun (_ : M) _ _ _ => by omega :
      Disjoint (univ.filter (orderOf · = 5)) (univ.filter (orderOf · = 3)))).symm.trans_le
        ((card_le_univ _).trans_eq (Nat.card_eq_fintype_card.symm.trans hM))
    have : 0 < Nat.card (Sylow 5 M) ∧ 0 < Nat.card (Sylow 3 M) := ⟨Nat.card_pos,
      Nat.card_pos⟩; omega
  have hk30 (K : Subgroup H) (hKN : K.Normal) (hK : Nat.card K = 30) : False := by
    have _ := hKN; exact (h30 hK).elim
      (fun h => let ⟨R, hN, hc⟩ := huniq 5 5 K h (hK ▸ hfp1 (by norm_num)); hk5 R hN (by omega))
      fun h => let ⟨R, hN, hc⟩ := huniq 3 3 K h (hK ▸ hfp1 (by norm_num)); hk34 R hN (Or.inl hc)
  have hk6 (K : Subgroup H) (hKN : K.Normal) (hK : Nat.card K = 6) : False := by
    have _ := hKN; have := K.card_eq_card_quotient_mul_card_subgroup; rw [hH, hK] at this
    obtain ⟨M, hN, hc⟩ := hquot 5 5 K (hn5 (by omega)) (hfp1 (by omega)); exact hk30 M hN (by omega)
  have hd : Nat.card N ∣ 60 :=
    ⟨_, by rw [← hH, mul_comm]; exact N.card_eq_card_quotient_mul_card_subgroup⟩
  have := Nat.le_of_dvd (by norm_num) hd; have : 0 < Nat.card N := Nat.card_pos
  by_cases h5 : 5 ∣ Nat.card N
  · obtain ⟨q, hq⟩ := hd
    have : q ≠ 0 := fun h => by simp [h] at hq
    rcases (by omega : q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | _
    exacts [Or.inr (eq_top_of_card_eq N (by omega)), (hk30 N hNN (by omega)).elim,
      (hk5 N hNN ⟨h5, by nlinarith⟩).elim]
  have hd' : Nat.card N ∣ 12 * 5 := hd
  have h12d := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_right hd'
  have h12l := Nat.le_of_dvd (by norm_num) h12d
  rcases (by generalize Nat.card N = k at h12d h12l; interval_cases k <;> omega :
      Nat.card N = 1 ∨ Nat.card N = 2 ∨ (Nat.card N = 3 ∨ Nat.card N = 4) ∨
        Nat.card N = 6 ∨ Nat.card N = 12) with h1 | h2 | h34 | h6 | h12
  exacts [Or.inl (Subgroup.card_eq_one.mp h1), False.elim (by
      have hq : Nat.card (H ⧸ N) = 30 := by
        have := N.card_eq_card_quotient_mul_card_subgroup; rw [hH, h2] at this; omega
      exact (h30 hq).elim
        (fun h => let ⟨M, hN, _⟩ := hquot 5 5 N h (hq ▸ hfp1 (by norm_num)); hk5 M hN (by omega))
        fun h => let ⟨M, hN, _⟩ := hquot 3 3 N h (hq ▸ hfp1 (by norm_num)); hk6 M hN (by omega)),
    (hk34 N hNN h34).elim, (hk6 N hNN h6).elim, False.elim <| by
    if hs3 : Nat.card (Sylow 3 N) = 1 then
      exact let ⟨R, hN, hc⟩ := huniq 3 3 N hs3 (h12 ▸ hfp1 (by norm_num)); hk34 R hN (Or.inl hc)
    else
    let _ := Fintype.ofFinite N; let _ := Classical.decEq N
    have : Nat.card (Sylow 3 N) % 3 = 1 := card_sylow_modEq_one 3 N
    have : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
    have := hcnt (M := N) 3 (h12 ▸ hfp1 (by norm_num))
    have hf4 : 2 ^ (Nat.card N).factorization 2 = 4 := h12 ▸ hfp (k := 2) (by norm_num)
    have hPc (P : Sylow 2 N) : Nat.card P.toSubgroup = 4 := P.card_eq_multiplicity.trans hf4
    have hno (P : Sylow 2 N) {g} (hg : g ∈ P.toSubgroup) (ho : orderOf g = 3) : False := by
      have d := hPc P ▸ orderOf_dvd_natCard (⟨g, hg⟩ : P.toSubgroup)
      rw [← orderOf_coe ⟨g, hg⟩, ho] at d; omega
    have _ : Subsingleton (Sylow 2 N) := ⟨fun P₁ P₂ => Sylow.ext (eq_of_le_of_card_ge
      (fun y hy => by_contra fun hy1 => by
        let _ := Classical.decPred (· ∈ P₁.toSubgroup)
        let s2 := univ.filter (· ∈ P₁.toSubgroup)
        have hu := (card_le_univ (insert y (univ.filter (orderOf · = 3) ∪ s2))).trans_eq
          (Nat.card_eq_fintype_card.symm.trans h12)
        have hs2 : s2.card = 4 := by
          simpa [s2, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hPc P₁
        rw [card_insert_of_notMem (by simpa only [s2, mem_union, mem_filter, mem_univ, true_and,
          not_or] using ⟨hno P₂ hy, hy1⟩), card_union_of_disjoint
          (disjoint_filter.mpr fun _ _ a b => hno P₁ b a), hs2] at hu; omega)
      (by rw [hPc, hPc])).symm⟩
    obtain ⟨R, hRN, hRc⟩ := huniq 2 4 N Nat.card_unique hf4; exact hk34 R hRN (Or.inr hRc)]

private lemma mat2Inv {K : Type u} [Field K] [CharZero K] (M : Matrix (Fin 2) (Fin 2) K)
    (hsq : M * M = 1) (hdet : M.det = 1) (hne : M ≠ 1) : M = -1 := by
  open Matrix in
  have htm : M.trace • M = (2 : K) • 1 := by
    have h : M * M = M.trace • M - M.det • 1 := ext fun i j => by
      fin_cases i <;> fin_cases j <;> (simp [mul_apply, trace, det_fin_two]; ring)
    rw [hsq, hdet, one_smul, eq_sub_iff_add_eq] at h; rw [← h, two_smul]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [det_smul, hdet] using congrArg det htm :
    M.trace ^ 2 = 2 ^ 2)).elim (fun h => absurd (smul_right_injective _ two_ne_zero (h ▸ htm)) hne)
    fun h => smul_right_injective _ (two_ne_zero (α := K))
      (neg_inj.mp (by rw [← neg_smul, ← h, htm, smul_neg,
        neg_neg] : -((2 : K) • M) = -((2 : K) • -1)))

private theorem okada5_not_groupAlg (k : Type u) [Field k] [CharZero k] (G : Type v) [Group G] :
    IsEmpty (MultiMat k okada5Dims ≃ₐ[k] MonoidAlgebra k G) := ⟨fun e0 => by
  open Finset Subgroup MonoidAlgebra Submodule Algebra QuotientGroup in
  let K := AlgebraicClosure k; let e : MultiMat K okada5Dims ≃ₐ[K] MonoidAlgebra K G :=
    (mmBaseChangeEquiv k K okada5Dims).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl e0).trans (maBaseChange k K G))
  obtain ⟨_, hGc, hab⟩ := groupAlgCardAb e
  let _ := Fintype.ofFinite G; let _ := Classical.decEq K
  have h120 : Nat.card G = 120 := by rw [hGc, mm_finrank]; simp [Fin.sum_univ_eight, okada5Dims]
  have hab2 : Nat.card (G ⧸ commutator G) = 2 := by
    rw [hab, Nat.card_congr (mmAlgHomEquiv K okada5Dims), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact card_eq_two.mpr ⟨0, 1, by simp, Finset.ext fun i => by
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      fin_cases i <;> (dsimp [okada5Dims]; simp)⟩
  set H := commutator G
  have hH60 : Nat.card H = 60 := by
    have := H.card_eq_card_quotient_mul_card_subgroup; rw [h120, hab2] at this; omega
  let πi i := (Pi.evalAlgHom K (fun j => Matrix (Fin (okada5Dims j)) (Fin (okada5Dims j)) K) i).comp
    e.symm.toAlgHom
  have hproj (i) : Function.Surjective (πi i) := fun M =>
    ⟨e fun j => if h : j = i then h ▸ M else 0, by simp [πi]⟩
  obtain ⟨t, _, ht2H, hsplit⟩ := index2Split H hab2
  have hcos (g) : g ∈ H ∨ g * t⁻¹ ∈ H := (hsplit g).imp_right fun h => by
    simpa [mul_assoc] using Normal.conj_mem inferInstance (t⁻¹ * g) h t
  by_cases hn5 : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5
  · obtain ⟨P, hPN, hP5⟩ := hn5; have _ := hPN
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; let _ := Fintype.ofFinite P
    obtain ⟨⟨x, hxP⟩, hxo⟩ :=
      exists_prime_orderOf_dvd_card (G := P) 5 (by rw [← Nat.card_eq_fintype_card, hP5])
    have hx5 : orderOf x = 5 := (orderOf_coe ⟨x, hxP⟩).trans hxo
    have hxm (m n : ℕ) (h : m % 5 = n % 5) : x ^ m = x ^ n := by
      rw [← pow_mod_orderOf, ← pow_mod_orderOf x n, hx5, h]
    have hzp {u} (hu : u ∈ P) : ∃ j : ZMod 5, x ^ j.val = u := by
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp
        ((eq_of_le_of_card_ge (zpowers_le.mpr hxP) (by rw [Nat.card_zpowers, hx5, hP5])).symm ▸ hu)
      have hm : (n % 5).toNat < 5 := by omega
      refine ⟨(n % 5).toNat, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm, ← zpow_natCast,
        Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
      conv_rhs => rw [← Int.emod_add_mul_ediv n 5, zpow_add, zpow_mul,
        (by norm_cast : x ^ (5 : ℤ) = x ^ 5), ← hx5, pow_orderOf_eq_one, one_zpow, mul_one]
    choose cj hcj using fun g : G => hzp (hPN.conj_mem x hxP g)
    have hmod {m n} (h : x ^ m = x ^ n) : m % 5 = n % 5 := hx5 ▸ pow_eq_pow_iff_modEq.mp h
    have hcm (a b : G) : cj (a * b) = cj a * cj b := ZMod.val_injective (n := 5) <| by
      rw [ZMod.val_mul, ← Nat.mod_eq_of_lt (cj (a * b)).val_lt]
      refine hmod ((hcj _).trans ?_); rw [pow_mul, hcj a]; change _ = MulAut.conj a x ^ _
      rw [← map_pow, MulAut.conj_apply, hcj b]; group
    have hci (g) : cj g * cj g⁻¹ = 1 := (hcm g g⁻¹).symm.trans <| mul_inv_cancel g ▸
      ZMod.val_injective (n := 5) ((Nat.mod_eq_of_lt (cj 1).val_lt).symm.trans
        (hmod (by simpa using hcj 1 : x ^ (cj 1).val = x ^ 1)))
    let φ : G →* (ZMod 5)ˣ := MonoidHom.mk'
      (fun g => ⟨cj g, cj g⁻¹, hci g, mul_comm (cj g⁻¹) (cj g) ▸ hci g⟩)
      fun a b => Units.ext (hcm a b)
    have hcr (g : G) (n : ℕ) : g * x ^ n = x ^ ((cj g).val * n) * g := eq_mul_of_mul_inv_eq
      (by change MulAut.conj g (x ^ n) = _; rw [map_pow, MulAut.conj_apply, ← hcj g, ← pow_mul])
    have hcH {h} (hh : h ∈ H) : Commute h x := by
      have e : cj h = 1 := congrArg Units.val (Abelianization.commutator_subset_ker φ hh)
      exact (by simpa [e, ZMod.val_one] using hcr h 1 : h * x = x * h)
    let π7 : MonoidAlgebra K G →ₐ[K] Matrix (Fin 8) (Fin 8) K := πi 7
    let ρ := π7.toMonoidHom.comp (of K G); let A := ρ x
    have hA5 : A ^ 5 = 1 := by rw [← map_pow, ← hx5, pow_orderOf_eq_one, map_one]
    have htZ : (A + A ^ 4) * ρ t = ρ t * (A + A ^ 4) := by
      have ht2 : cj t * cj t = 1 :=
        (hcm t t).symm.trans (congrArg Units.val (Abelianization.commutator_subset_ker φ ht2H))
      have hr (n) : ρ t * A ^ n = A ^ ((cj t).val * n) * ρ t := by
        simpa only [map_mul, map_pow] using congrArg ρ (hcr t n)
      have hj : cj t = 1 ∨ cj t = 4 := by
        generalize cj t = v at ht2 ⊢; fin_cases v <;>
          first | exact Or.inl rfl | exact Or.inr rfl | cases ht2
      rw [mul_add, add_mul, hr 4, ← pow_one A, hr 1, pow_one]; rcases hj with h | h <;> rw [h]
      · simp [ZMod.val_one]
      · have h16 : A ^ 16 = A := by change ρ x ^ 16 = ρ x; rw [← map_pow, hxm 16 1 rfl, pow_one]
        have hv : (4 : ZMod 5).val = 4 := rfl; rw [hv, add_comm]; simp only [h16]
    have hhZ (h) (hm : h ∈ H) : (A + A ^ 4) * ρ h = ρ h * (A + A ^ 4) :=
      (((hcH hm).map ρ).add_right (((hcH hm).map ρ).pow_right 4)).symm.eq
    have hZc : A + A ^ 4 = (A + A ^ 4) 0 0 • 1 := matCenter fun M => by
      obtain ⟨y, rfl⟩ := (hproj 7 : Function.Surjective π7) M
      rw [← (basis G K).sum_repr y]; change _ * π7 _ = π7 _ * _
      rw [map_sum, mul_sum, sum_mul]; refine sum_congr rfl fun g _ => ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      exact congrArg _ ((hcos g).elim (hhZ g) fun hg => by
        change (A + A ^ 4) * ρ g = ρ g * (A + A ^ 4)
        rw [(by group : g = g * t⁻¹ * t), map_mul, ← mul_assoc, hhZ _ hg, mul_assoc, htZ,
          mul_assoc])
    have hA2 : A * A = (A + A ^ 4) 0 0 • A - 1 := eq_sub_of_add_eq <| by
      simpa [mul_add, ← pow_succ', hA5, mul_smul_comm] using congrArg (A * ·) hZc
    have hAW (j : ℕ) : A ^ j ∈ span K ({1, A} : Set _) := by
      induction j using Nat.strong_induction_on with | h j ih => match j with
        | 0 => exact subset_span (by simp)
        | 1 => simpa using subset_span (by simp : A ∈ _)
        | n + 2 =>
          rw [pow_succ, pow_succ, mul_assoc, hA2, mul_sub, mul_smul_comm, mul_one, ← pow_succ]
          exact sub_mem (smul_mem _ _ (ih (n + 1) (by omega))) (ih n (by omega))
    have hQ : Nat.card (G ⧸ P) = 24 := by
      have := P.card_eq_card_quotient_mul_card_subgroup; rw [h120, hP5] at this; omega
    let _ := Fintype.ofFinite (G ⧸ P); choose rep hrep using mk'_surjective P
    let S : Finset (Matrix (Fin 8) (Fin 8) K) := univ.biUnion fun q => {ρ (rep q), ρ (rep q) * A}
    have hSc : S.card ≤ 48 := card_biUnion_le.trans ((sum_le_sum fun _ _ => card_le_two).trans
      (by simp [← Nat.card_eq_fintype_card, hQ]))
    refine notSurjSpan π7 (hproj 7) S (by omega) fun g => ?_
    obtain ⟨j, hxj⟩ := hzp (QuotientGroup.eq.mp (hrep (mk g)))
    obtain ⟨a, b, hab⟩ := mem_span_pair.mp (hAW j.val)
    have hS {M} (h : M = ρ (rep (mk g)) ∨ M = ρ (rep (mk g)) * A) : M ∈ span K (S : Set _) :=
      subset_span (mem_biUnion.mpr ⟨mk g, mem_univ _, by simpa using h⟩)
    change ρ g ∈ _; rw [(by rw [hxj, mul_inv_cancel_left] : g = rep _ * x ^ j.val), map_mul,
      map_pow, hab.symm, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
    exact add_mem (smul_mem _ _ (hS (Or.inl rfl))) (smul_mem _ _ (hS (Or.inr rfl)))
  · have hsimp := simpleCard60 H hH60 hn5
    let π2 : MonoidAlgebra K G →ₐ[K] Matrix (Fin 2) (Fin 2) K := πi 2
    let ρ2 := algHomUnits π2; let ρH := ρ2.comp H.subtype
    rcases hsimp ρH.ker with hker | hker
    · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let _ := Fintype.ofFinite H
      obtain ⟨u, hu2⟩ :=
        exists_prime_orderOf_dvd_card (G := H) 2 (by rw [← Nat.card_eq_fintype_card, hH60]; omega)
      have hneg := mat2Inv (ρH u).val
        (by have h1 : u ^ 2 = 1 := hu2 ▸ pow_orderOf_eq_one u
            rw [← Units.val_mul, ← map_mul, ← sq, h1, map_one, Units.val_one])
        (by simpa [ρH] using congrArg Units.val (Abelianization.commutator_subset_ker
          ((Units.map (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) K →* K)).comp ρ2)
          u.2))
        fun h1 => by
          have : u = 1 := (MonoidHom.ker_eq_bot_iff ρH).mp hker
            (Units.ext (h1.trans (by rw [map_one, Units.val_one])))
          simp [this] at hu2
      have hcu (h : H) : h * u * h⁻¹ = u := (MonoidHom.ker_eq_bot_iff ρH).mp hker <| Units.ext <| by
        rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hneg, mul_neg, mul_one,
          neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have _ : (zpowers u).Normal := ⟨fun _ ⟨n, hn⟩ h => hn ▸ ⟨n, by
        change u ^ n = MulAut.conj h (u ^ n); rw [map_zpow]; exact congrArg (· ^ n) (hcu h).symm⟩⟩
      have hzc : Nat.card (zpowers u) = 2 := by rw [Nat.card_zpowers, hu2]
      rcases hsimp (zpowers u) with h | h <;>
        [rw [h, card_bot] at hzc; rw [h, card_top, hH60] at hzc] <;> omega
    · refine notSurjSpan π2 (hproj 2) {1, (ρ2 t).val}
        (lt_of_le_of_lt card_le_two (by omega)) fun g => subset_span ?_
      have h1 {u} (hu : u ∈ H) : (ρ2 u).val = 1 := by
        have hm : (⟨u, hu⟩ : H) ∈ ρH.ker := hker.symm ▸ mem_top _; exact congrArg Units.val hm
      change (ρ2 g).val ∈ _; rcases hcos g with hg | hg; · simp [h1 hg]
      rw [(by group : g = g * t⁻¹ * t), map_mul, Units.val_mul, h1 hg, one_mul]; simp⟩

private lemma cycle3MemComm {α : Type u} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c ∈ commutator (Equiv.Perm α) := by
  open Equiv in
  rw [(Equiv.ext fun x => by
    simp only [swap_inv, Perm.coe_mul, Function.comp_apply]
    rcases eq_or_ne x a with rfl | ha; · simp [swap_apply_of_ne_of_ne, hab, hac, hbc.symm, hac.symm]
    rcases eq_or_ne x b with rfl | hb
    · simp [swap_apply_of_ne_of_ne, hab.symm, hbc, hbc.symm, hac.symm]
    rcases eq_or_ne x c with rfl | hc; · simp [swap_apply_of_ne_of_ne, hab.symm, hbc]
    simp [swap_apply_of_ne_of_ne, ha, hb, hc] :
    swap a b * swap b c = swap a b * swap a c * (swap a b)⁻¹ * (swap a c)⁻¹),
    ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma homSwapEq {m : ℕ} (hm : 1 ≤ m) {M : Type u} [Monoid M]
    (f : Equiv.Perm (Fin (m + 1)) →* M)
    (h3 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → f (Equiv.swap a b * Equiv.swap b c) = 1)
    {a b : Fin (m + 1)} (hab : a ≠ b) : f (Equiv.swap a b) = f (Equiv.swap 0 1) := by
  open Equiv in
  have hs {u v w} (p : u ≠ v) (q : v ≠ w) (r : u ≠ w) : f (swap u v) = f (swap v w) := by
    rw [← one_mul (f (swap v w)), ← h3 u v w p q r, map_mul, mul_assoc, ← map_mul, swap_mul_self,
      map_one, mul_one]
  have h01 : (0 : Fin (m + 1)) ≠ 1 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  have h0 {x} (hx : x ≠ 0) : f (swap x 0) = f (swap 0 1) :=
    (eq_or_ne x 1).elim (fun h => by subst h; exact congrArg f (swap_comm 1 0)) (hs hx h01)
  rcases eq_or_ne a 0 with rfl | ha; · exact (congrArg f (swap_comm 0 b)).trans (h0 hab.symm)
  exact (eq_or_ne b 0).elim (fun h => h ▸ h0 ha) fun hb => (hs hab hb ha).trans (h0 hb)

private lemma prodMatFst {K : Type u} {A : Type v} {B : Type w} {R : Type v'}
    [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring R] [Algebra K R]
    [Module.Finite K R] [Nontrivial R] {n : ℕ} (hn : Module.finrank K R < n)
    (φ : A × Matrix (Fin n) (Fin n) B →ₐ[K] R) {c : K} (hc : φ (1, 0) = c • 1) :
    φ (1, 0) = 1 ∧ φ (0, 1) = 0 := by
  have hcs : c * c = c := smul_left_injective K (one_ne_zero (α := R)) <| by
    have hm : ((1, 0) : A × Matrix (Fin n) (Fin n) B) * (1, 0) = (1, 0) := by ext <;> simp
    simpa [hc, smul_mul_smul_comm, mul_smul] using (map_mul φ (1, 0) (1,
      0)).symm.trans (congrArg φ hm)
  rcases eq_or_ne c 0 with rfl | hc0
  · let e (i j : Fin n) : A × Matrix (Fin n) (Fin n) B := (0, Matrix.single i j 1)
    have hnz (i) : φ (e i i) ≠ 0 := fun hi => one_ne_zero (α := R) <| by
      have hp : (1 : A × Matrix (Fin n) (Fin n) B) = (1, 0) + ∑ j, e j i * e i i * e i j :=
        Prod.ext (by simp [Prod.fst_sum, e]) (Matrix.ext fun a b => by
          simp only [Prod.snd_add, zero_add, Prod.snd_sum, e, Prod.mk_mul_mk, Matrix.sum_apply,
            Matrix.single_mul_single_same, one_mul, Matrix.single_apply]
          rcases eq_or_ne a b with rfl | h
          · simp [Matrix.one_apply_eq]
          · rw [Prod.snd_one, Matrix.one_apply_ne h, eq_comm, Finset.sum_eq_zero]; rintro _ _
            split_ifs with hc; exacts [absurd (hc.1.symm.trans hc.2) h, rfl])
      simpa [map_add, map_sum, map_mul, hc, hi] using (congrArg φ hp).symm.trans φ.map_one
    have ho (i j) : φ (e i i) * φ (e j j) = if i = j then φ (e i i) else 0 := by
      rw [← map_mul]; rcases eq_or_ne i j with rfl | h
      · simp [e]
      · rw [if_neg h, ← φ.map_zero]; exact congrArg φ (Prod.ext (zero_mul 0)
          (by change Matrix.single _ _ _ * Matrix.single _ _ _ = 0; simp [h]))
    have hle := (linearIndependent_iff'.mpr fun S a hs i hi => by
      have h := congrArg (φ (e i i) * ·) hs
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, ho, smul_ite, smul_zero, Finset.sum_ite_eq,
        hi, ↓reduceIte, mul_zero] at h
      exact (smul_eq_zero.mp h).resolve_right (hnz i) :
      LinearIndependent K fun i => φ (e i i)).fintype_card_le_finrank
    simp at hle; omega
  · have he : φ (1, 0) = 1 := by rw [hc, mul_left_cancel₀ hc0 (hcs.trans (mul_one c).symm),
    one_smul]
    have h0 : 1 + φ (0, 1) = 1 := by
      simpa [he] using (map_add φ (1, 0) (0, 1)).symm.trans
        ((congrArg φ (by ext <;> simp : _ = (1 : A × Matrix (Fin n) (Fin n) B))).trans φ.map_one)
    exact ⟨he, add_left_cancel (h0.trans (add_zero 1).symm)⟩

private lemma noSurjProdMat2 (K : Type u) [Field K] [CharZero K] (m : ℕ) (hm : 4 ≤ m)
    (π : (MonoidAlgebra K (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra K (Equiv.Perm (Fin m)))) →ₐ[K]
      Matrix (Fin 2) (Fin 2) K) (hsurj : Function.Surjective π) : False := by
  open Finset Equiv Algebra in
  obtain ⟨hZ1, h01⟩ := prodMatFst (by simp [Module.finrank_matrix]; omega) π
    (matCenter fun M => by
      obtain ⟨p, rfl⟩ := hsurj M; rw [← map_mul, ← map_mul]; congr 1; ext <;> simp)
  let π1 := prodFstHom π hZ1; let f := algHomUnits π1
  have hs1 : Function.Surjective π1 := fun M => let ⟨⟨u, N⟩, h⟩ := hsurj M; ⟨u, h ▸ by
    change π (u, 0) = π (u, N)
    rw [(by ext <;> simp : (u, N) = (u, 0) + (0, 1) * (0, N)), map_add, map_mul, h01]; simp⟩
  have hdbl {a b c d : Fin (m + 1)} (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
      ∃ ε : K, ε ^ 2 = 1 ∧ (f (swap a b * swap c d)).val = ε • 1 := by
    set g := swap a b * swap c d
    have hcm : Commute (swap a b) (swap c d) := (Perm.disjoint_swap_swap (by simp [h])).commute
    have hgc : g ∈ commutator _ := (by simp [g, mul_assoc, ← mul_assoc (swap b c)] :
      g = swap a b * swap b c * (swap b c * swap c d)) ▸
      mul_mem (cycle3MemComm h.1 h.2.2.2.1 h.2.1)
        (cycle3MemComm h.2.2.2.1 h.2.2.2.2.2 h.2.2.2.2.1)
    have hsq : (f g).val * (f g).val = 1 := by
      rw [← Units.val_mul, ← map_mul, (by dsimp [g]; rw [mul_assoc, ← mul_assoc (swap c d),
        ← hcm.eq, mul_assoc, swap_mul_self, mul_one, swap_mul_self] : g * g = 1)]; simp
    exact (eq_or_ne (f g).val 1).elim (fun e => ⟨1, one_pow 2, by simp [e]⟩) fun e =>
      let dm : Matrix (Fin 2) (Fin 2) K →* K := Matrix.detMonoidHom
      have hd : (f g).val.det = 1 := by
        simpa [dm] using congrArg Units.val
          (Abelianization.commutator_subset_ker ((Units.map dm).comp f) hgc)
      ⟨-1, by norm_num, by simp [mat2Inv _ hsq hd e]⟩
  have h3 (a b c) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : f (swap a b * swap b c) = 1 := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by
      have hd := card_sdiff_add_card_inter (univ : Finset (Fin (m + 1))) {a, b, c}
      have : (univ ∩ ({a, b, c} : Finset _)).card ≤ 3 :=
        (card_le_card inter_subset_right).trans card_le_three
      rw [card_univ, Fintype.card_fin] at hd; omega : 1 < (univ \ {a, b, c}).card)
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu hv
    obtain ⟨ε₁, h1, hf1⟩ := hdbl ⟨huv, hu.1, hu.2.1, hv.1, hv.2.1, hab⟩
    obtain ⟨ε₂, h2, hf2⟩ := hdbl ⟨huv, hu.2.1, hu.2.2, hv.2.1, hv.2.2, hbc⟩
    have hfc : (f (swap a b * swap b c)).val = (ε₁ * ε₂) • 1 := by
      have hd1 : swap u v * swap a b = swap a b * swap u v :=
        (Perm.disjoint_swap_swap (by simp [huv, hab, hu.1, hu.2.1, hv.1, hv.2.1])).commute.eq
      rw [(by rw [← mul_assoc, mul_assoc (swap u v), ← hd1, ← mul_assoc (swap u v),
        swap_mul_self, one_mul] : swap a b * swap b c = swap u v * swap a b * (swap u v * swap b
          c)),
        map_mul, Units.val_mul, hf1, hf2, smul_mul_smul_comm, mul_one]
    have hcb : (swap a b * swap b c) ^ 3 = 1 := by
      rw [swap_comm a b, ← (Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac).orderOf,
        pow_orderOf_eq_one]
    have h31' : (ε₁ * ε₂) ^ 3 = 1 := by
      have e := congrArg (fun w : (Matrix (Fin 2) (Fin 2) K)ˣ => w.val 0 0) (congrArg f hcb)
      rw [map_pow, map_one, Units.val_pow_eq_pow_val, hfc, smul_pow, one_pow] at e
      simpa using e
    rw [pow_succ, mul_pow, h1, h2, one_mul, one_mul] at h31'
    exact Units.ext (by rw [hfc, h31', one_smul, Units.val_one])
  let _ := Classical.decEq (Matrix (Fin 2) (Fin 2) K)
  refine notSurjSpan π1 hs1 {1, (f (swap 0 1)).val}
    (lt_of_le_of_lt card_le_two (by omega)) fun σ => Submodule.subset_span ?_
  rcases (Perm.swap_induction_on σ (Or.inl f.map_one) fun _ _ _ hab ih => by
    rw [map_mul, homSwapEq (by omega) f h3 hab]; exact ih.symm.imp
      (fun h => by rw [h, ← map_mul, swap_mul_self, map_one]) fun h => by rw [h, mul_one] :
    f σ = 1 ∨ f σ = f (swap 0 1)) with h | h <;>
    (change (f σ).val ∈ _; simp [congrArg Units.val h])

private noncomputable def symBicrossBC (k : Type u) (K : Type w) [CommRing k] [CommRing K]
    [Algebra k K] (m : ℕ) : K ⊗[k] SymBicross k m ≃ₐ[K] SymBicross K m := by
  open Finset TensorProduct Algebra in
  let _ : Algebra k (SymBicross K m) := ((algebraMap K _).comp (algebraMap k K)).toAlgebra'
    fun r => commutes (algebraMap k K r)
  have _ := IsScalarTower.of_algebraMap_eq' (R := k) (S := K) (A := SymBicross K m) rfl
  let fk : SymBicross k m →ₐ[k] SymBicross K m :=
    { toFun := fun f => ⟨algebraMap k K ∘ f.val⟩, map_zero' := bc_ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => bc_ext (funext fun _ => map_add ..)
      map_one' := bc_ext (funext fun p => by
        change algebraMap k K (if p.2 = 1 then 1 else 0) = ite ..; split_ifs <;> simp)
      map_mul' := fun _ _ => bc_ext (funext fun _ => by
        change algebraMap k K (∑ _, _) = ∑ _, _; simp)
      commutes' := fun c => bc_ext (funext fun p => by
        change algebraMap k K (c * if p.2 = 1 then 1 else 0) = _ * ite ..; split_ifs <;> simp) }
  let fwd := Algebra.TensorProduct.lift (ofId K _) fk fun _ _ => commutes _ _
  have hfw (c) (f : SymBicross k m) (p) : (fwd (c ⊗ₜ[k] f)).val p =
    c * algebraMap k K (f.val p) := by
    change (ofId K _ c * fk f).val _ = _
    rw [ofId_apply, algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
  have hvs (s : Finset (Multiplicative (ZMod (m + 2)) × Equiv.Perm (Fin (m + 1))))
      (g : _ → SymBicross K m) (p) : (∑ q ∈ s, g q).val p = ∑ q ∈ s, (g q).val p :=
    Finset.induction_on s rfl fun _ _ ha ih => by
      rw [sum_insert ha, sum_insert ha]; exact congrArg (_ + ·) ih
  refine AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap fwd.toLinearMap
    { toFun := fun f => ∑ p, f.val p ⊗ₜ[k] bcE p.1 p.2
      map_add' := fun f g => by
        change ∑ p, (f.val p + g.val p) ⊗ₜ[k] _ = _; simp [add_tmul, sum_add_distrib]
      map_smul' := fun c f => by
        change ∑ p, (c * f.val p) ⊗ₜ[k] _ = _; simp [smul_sum, smul_tmul'] }
    (LinearMap.ext fun f => bc_ext (funext fun p =>
      ((congrArg (·.val p) (map_sum fwd (fun q => f.val q ⊗ₜ[k] bcE q.1 q.2) univ)).trans
        (hvs univ _ p)).trans (by simp [hfw, bcE, Pi.single_apply, apply_ite (algebraMap k K)])))
    (LinearMap.ext fun z => TensorProduct.inductionOn z
      (fun c f => by
        change ∑ q, (fwd (c ⊗ₜ[k] f)).val q ⊗ₜ[k] bcE (M := symMatchedPair m) q.1 q.2 = c ⊗ₜ[k] f
        simp_rw [hfw]; conv_rhs => rw [bc_eq_sum f]
        simp_rw [tmul_sum, ← sum_product', univ_product_univ, tmul_smul, smul_tmul',
          Algebra.smul_def, mul_comm])
      fun _ _ a b => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at *; rw [a, b]))
    fwd.map_one fwd.map_mul

private noncomputable def index2Ext {G : Type v} {M : Type u} [Group G] [Monoid M]
    (H : Subgroup G) [H.Normal] {t : G} (ht2 : t * t ∈ H) (hsp : ∀ g, g ∈ H ∨ t⁻¹ * g ∈ H)
    [DecidablePred (· ∈ H)] (D : H →* M) (T0 : M) (hT : T0 * T0 = D ⟨t * t, ht2⟩)
    (hc : ∀ a, D a * T0 = T0 * D ((MulAut.conjNormal t⁻¹) a)) : G →* M where
  toFun g := if h : g ∈ H then D ⟨g, h⟩ else T0 * D ⟨t⁻¹ * g, (hsp g).resolve_left h⟩
  map_one' := (dif_pos H.one_mem).trans D.map_one
  map_mul' g₁ g₂ := by
    by_cases h1 : g₁ ∈ H <;> by_cases h2 : g₂ ∈ H
    · rw [dif_pos h1, dif_pos h2, dif_pos (mul_mem h1 h2), ← D.map_mul]; rfl
    · rw [dif_pos h1, dif_neg h2, dif_neg fun h => h2 (by simpa using mul_mem (inv_mem h1) h),
        ← mul_assoc (D _), hc, mul_assoc T0, ← D.map_mul]
      exact congrArg (T0 * D ·) (Subtype.ext (by change _ = t⁻¹ * g₁ * t⁻¹⁻¹ * _; group))
    · rw [dif_neg h1, dif_pos h2, dif_neg fun h => h1 (by simpa using mul_mem h (inv_mem h2)),
        mul_assoc T0, ← D.map_mul];
          exact congrArg (T0 * D ·) (Subtype.ext (mul_assoc t⁻¹ g₁ g₂).symm)
    · have h12 : g₁ * g₂ ∈ H := by
        simpa [mul_assoc] using mul_mem (mul_mem ht2 (Subgroup.Normal.conj_mem ‹_› _
          ((hsp g₁).resolve_left h1) t⁻¹)) ((hsp g₂).resolve_left h2)
      rw [dif_neg h1, dif_neg h2, dif_pos h12, mul_assoc T0, ← mul_assoc (D _), hc, ← mul_assoc T0,
        ← mul_assoc T0, hT, ← D.map_mul, ← D.map_mul]
      exact congrArg D (Subtype.ext (by change _ = t * t * (t⁻¹ * _ * t⁻¹⁻¹) * _; group))

private theorem symBicross_ge6_group (k : Type u) [Field k] [CharZero k] {m : ℕ} (hm : 4 ≤ m)
    (G : Type v) [Group G] (e0 : SymBicross k m ≃ₐ[k] MonoidAlgebra k G) :
    Finite G ∧ Nat.card G = (m + 2).factorial ∧
      Nat.card (G ⧸ commutator G) = 2 ∧ ¬Group.IsSolvable G := by
  open Finset MonoidAlgebra Equiv Algebra in
  let K := AlgebraicClosure k; let R0 := MonoidAlgebra K (Perm (Fin m))
  let P := MonoidAlgebra K (Perm (Fin (m + 1))) × Matrix (Fin (m + 1)) (Fin (m + 1)) R0
  let e : P ≃ₐ[K] MonoidAlgebra K G := (symBicrossOrbitEquiv K m).symm.trans
    ((symBicrossBC k K m).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl e0).trans (maBaseChange k K G)))
  obtain ⟨hfin, hGc, hab⟩ := groupAlgCardAb e
  have hfact : Nat.card G = (m + 2).factorial := by
    rw [hGc, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_eq_card_basis (basis (Perm (Fin (m + 1))) K),
      Module.finrank_eq_card_basis (basis (Perm (Fin m)) K)]
    simp [Fintype.card_perm, Nat.factorial_succ]; ring
  have h01 : (0 : Fin (m + 1)) ≠ 1 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  have hab2 : Nat.card (G ⧸ commutator G) = 2 := by
    let sgn : Perm (Fin (m + 1)) →* K :=
      ((Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ)).comp Perm.sign
    let mkCh (g : Perm (Fin (m + 1)) →* K) : P →ₐ[K] K := (lift K K _ g).comp (AlgHom.fst K _ _)
    refine hab.trans <| Nat.card_eq_two_iff.mpr ⟨mkCh 1, mkCh sgn, fun h => (two_ne_zero (α := K))
      (by have h1 := AlgHom.congr_fun h (single (swap 0 1) 1, 0)
          change lift K K _ 1 (single _ 1) = lift K K _ sgn (single _ 1) at h1
          rw [lift_single, lift_single, one_smul, one_smul, MonoidHom.one_apply] at h1
          have h2 : (1 : K) = -1 := by simpa [sgn, Perm.sign_swap h01] using h1
          linear_combination h2), Set.ext fun φ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨he1, h10⟩ := prodMatFst (by simp; omega) φ (c := φ (1, 0)) (by simp)
    let f := algHomUnits (prodFstHom φ he1)
    have hsw {a b} (h : a ≠ b) : f (swap a b) = f (swap 0 1) := (homSwapEq (by omega) f
      fun _ _ _ p q r => Abelianization.commutator_subset_ker f (cycle3MemComm p q r)) h
    have hext (g) (hg : (f (swap 0 1)).val = g (swap 0 1)) (hgs : ∀ {a b}, a ≠ b → g (swap a b) =
        g (swap 0 1)) : φ = mkCh g := AlgHom.ext fun ⟨u, M⟩ => by
      conv_lhs => rw [(by ext <;> simp : ((u, M) : P) = (u, 0) + (0, 1) * (0, M)), map_add,
        map_mul, h10, zero_mul, add_zero]
      exact AlgHom.congr_fun (maHomExt fun σ =>
        (Perm.swap_induction_on σ (by simp) fun _ _ _ h ih => by
          rw [map_mul, Units.val_mul, hsw h, hg, ih, map_mul, hgs h, mul_comm] : (f σ).val = g σ
        ).trans (by change g σ = lift K K _ g (single σ 1); simp) :
        prodFstHom φ he1 = lift K K _ g) u
    exact (sq_eq_one_iff.mp (by rw [sq, ← Units.val_mul, ← map_mul, swap_mul_self, map_one,
      Units.val_one] : (f (swap 0 1)).val ^ 2 = 1)).imp (fun hs => hext 1 hs fun _ => rfl) fun hs =>
      hext sgn (by simp [hs, sgn, Perm.sign_swap h01]) fun h => by
        simp [sgn, Perm.sign_swap h, Perm.sign_swap h01]
  refine ⟨hfin, hfact, hab2, fun _ => ?_⟩
  let _ := Fintype.ofFinite G; set H := commutator G; have hH1 : 1 < Nat.card H := by
    have hl := H.card_eq_card_quotient_mul_card_subgroup; rw [hfact, hab2] at hl
    have := (by norm_num : 720 ≤ Nat.factorial 6).trans (Nat.factorial_le (by omega : 6 ≤ m + 2));
      omega
  have _ := Finite.one_lt_card_iff_nontrivial.mp hH1
  have _ := Finite.of_surjective (Abelianization.of (G := H)) QuotientGroup.mk_surjective
  obtain ⟨α, hα⟩ : ∃ α : Abelianization H →* Kˣ, α ≠ 1 :=
    @exists_ne _ (Finite.one_lt_card_iff_nontrivial.mp <| by
      rw [finAbCharCard K]; change 1 < Nat.card (H ⧸ commutator H)
      have := (commutator H).card_eq_card_quotient_mul_card_subgroup
      have : 0 < Nat.card (H ⧸ commutator H) := Nat.card_pos
      refine lt_of_le_of_ne (by omega) fun h => ?_
      have ht := Subgroup.eq_top_of_card_eq (commutator H) (by nlinarith)
      obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable H).solvable
      have ha (j) : derivedSeries H j = ⊤ :=
        Nat.rec rfl (fun j ih => (derivedSeries_succ H j).trans (ih.symm ▸ ht)) j
      exact top_ne_bot ((ha k).symm.trans hk)) 1
  let ψ := α.comp Abelianization.of; obtain ⟨t, htH, ht2H, hsplit⟩ := index2Split H hab2
  let _ := Classical.decPred (· ∈ H); let conjT := (MulAut.conjNormal (H := H) t⁻¹).toMonoidHom
  let ψt := ψ.comp conjT
  rcases eq_or_ne ψt ψ with hinv | hinv
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (ψ ⟨t * t, ht2H⟩ : K) two_pos
    let β := Units.mk0 b fun h => (ψ ⟨t * t, ht2H⟩).ne_zero (by rw [← hb, h, sq, zero_mul])
    let χ := index2Ext H ht2H hsplit ψ β (Units.ext (by simpa [β, sq] using hb)) fun a => by
      rw [mul_comm]; exact congrArg (β * ·) (DFunLike.congr_fun hinv a).symm
    exact hα <| MonoidHom.ext fun q => QuotientGroup.induction_on q fun x =>
      (by simpa [χ, index2Ext, dif_pos x.2] using
        Abelianization.commutator_subset_ker χ x.2 : ψ x = 1)
  · have hψ2 (a) : (ψ (conjT (conjT a))).val = (ψ a).val := congrArg Units.val <| by
      have he : conjT (conjT a) = ⟨t * t, ht2H⟩⁻¹ * a * ⟨t * t, ht2H⟩ := Subtype.ext
        (by change t⁻¹ * (t⁻¹ * a.1 * t⁻¹⁻¹) * t⁻¹⁻¹ = (t * t)⁻¹ * a.1 * (t * t); group)
      rw [he, map_mul, map_mul, map_inv, mul_comm _ (ψ a), mul_assoc, inv_mul_cancel, mul_one]
    let c0 := (ψ ⟨t * t, ht2H⟩).val
    let D : H →* Matrix (Fin 2) (Fin 2) K := ⟨⟨fun a => !![(ψ a).val, 0; 0, (ψt a).val],
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let ρ := index2Ext H ht2H hsplit D !![0, c0; 1, 0]
      (by have htt : ψt ⟨t * t, ht2H⟩ = ψ ⟨t * t, ht2H⟩ :=
            congrArg ψ (Subtype.ext (by change t⁻¹ * (t * t) * t⁻¹⁻¹ = _; group))
          ext i j; fin_cases i <;> fin_cases j <;> simp [D, c0, htt])
      fun a => by
        ext i j; fin_cases i <;> fin_cases j
        · simp [D]
        · simpa [D, ψt, conjT, mul_comm] using congrArg (c0 * ·) (hψ2 a).symm
        · simp [D, ψt, conjT]
        · simp [D]
    let πG := lift K (Matrix (Fin 2) (Fin 2) K) G ρ; let S := πG.range
    have hsG : Function.Surjective πG := fun M => by
      obtain ⟨h₀, hh₀⟩ : ∃ h₀, (ψ h₀).val ≠ (ψt h₀).val := by_contra fun ha =>
        hinv (MonoidHom.ext fun h => Units.ext (by_contra fun hn => ha ⟨h, Ne.symm hn⟩))
      have hd1 : !![(1 : K), 0; 0, 0] ∈ S :=
        ⟨((ψ h₀).val - (ψt h₀).val)⁻¹ • (single h₀.1 1 - (ψt h₀).val • 1), by
          change πG (_ • (_ - _)) = _; rw [map_smul, map_sub, (lift_single _ h₀.1 1).trans
            ((one_smul K _).trans (dif_pos h₀.2)), map_smul, map_one]
          ext i j; fin_cases i <;> fin_cases j <;> simp [D, inv_mul_cancel₀ (sub_ne_zero.mpr hh₀)]⟩
      have htM : !![(0 : K), c0; 1, 0] ∈ S := ⟨single t 1, ((lift_single _ t 1).trans
        (one_smul K _)).trans ((dif_neg htH).trans (by
          rw [(Subtype.ext (inv_mul_cancel t) : (⟨t⁻¹ * t, _⟩ : H) = 1), D.map_one, mul_one]))⟩
      have h01' := S.smul_mem (mul_mem hd1 htM) c0⁻¹; have h10' := mul_mem htM hd1
      have h11' := sub_mem S.one_mem hd1
      have hmem := add_mem (add_mem (add_mem (S.smul_mem hd1 (M 0 0)) (S.smul_mem h01' (M 0 1)))
        (S.smul_mem h10' (M 1 0))) (S.smul_mem h11' (M 1 1))
      let E : Matrix (Fin 2) (Fin 2) K := M 0 0 • !![1, 0; 0, 0] +
        M 0 1 • c0⁻¹ • (!![1, 0; 0, 0] * !![0, c0; 1, 0]) +
        M 1 0 • (!![0, c0; 1, 0] * !![1, 0; 0, 0]) + M 1 1 • (1 - !![1, 0; 0, 0])
      have hE : E = M := Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [E]
      exact hE ▸ (hmem : E ∈ S)
    exact noSurjProdMat2 K m hm (πG.comp e.toAlgHom) (hsG.comp e.surjective)

private structure WHA (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] where
  comul : A →ₗ[k] A ⊗[k] A
  counit : A →ₗ[k] k
  antipode : A →ₗ[k] A
  coassoc : TensorProduct.assoc k A A A ∘ₗ comul.rTensor A ∘ₗ comul = comul.lTensor A ∘ₗ comul
  left_counit : TensorProduct.lid k A ∘ₗ counit.rTensor A ∘ₗ comul = LinearMap.id
  right_counit : TensorProduct.rid k A ∘ₗ counit.lTensor A ∘ₗ comul = LinearMap.id
  comul_mul : ∀ x y : A, comul (x * y) = comul x * comul y
  comul_one_left :
    (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] comul 1) =
      comul.lTensor A (comul 1)
  comul_one_right :
    ((1 : A) ⊗ₜ[k] comul 1) * (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) =
      comul.lTensor A (comul 1)
  counit_mul_left : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map
      (counit ∘ₗ LinearMap.mulLeft k x) (counit ∘ₗ LinearMap.mulRight k z) (comul y))
  counit_mul_right : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map
      (counit ∘ₗ LinearMap.mulRight k z) (counit ∘ₗ LinearMap.mulLeft k x) (comul y))
  mul_antipode_right : ∀ x : A, LinearMap.mul' k A (antipode.lTensor A (comul x)) =
    (TensorProduct.lid k A) ((counit ∘ₗ LinearMap.mulRight k x).rTensor A (comul 1))
  mul_antipode_left : ∀ x : A, LinearMap.mul' k A (antipode.rTensor A (comul x)) =
    (TensorProduct.rid k A) ((counit ∘ₗ LinearMap.mulLeft k x).lTensor A (comul 1))
  antipode_triple : ∀ x : A, LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm
        (TensorProduct.map antipode (TensorProduct.map LinearMap.id antipode)
          (comul.lTensor A (comul x))))) = antipode x

private def whaEpsT {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (W : WHA k A) : A →ₗ[k] A where
  toFun x := (TensorProduct.lid k A) ((W.counit ∘ₗ LinearMap.mulRight k x).rTensor A (W.comul 1))
  map_add' x y := by rw [(LinearMap.ext fun _ => by simp [mul_add] : W.counit ∘ₗ
    LinearMap.mulRight k (x + y) = W.counit ∘ₗ LinearMap.mulRight k x +
      W.counit ∘ₗ LinearMap.mulRight k y), LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  map_smul' c x := by rw [(LinearMap.ext fun _ => by simp [Algebra.mul_smul_comm] : W.counit ∘ₗ
    LinearMap.mulRight k (c • x) = c • (W.counit ∘ₗ LinearMap.mulRight k x)),
    LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

private lemma whaEpsTOne {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (W : WHA k A) : whaEpsT W 1 = 1 := by
  simpa [whaEpsT, (LinearMap.ext fun _ => by simp : W.counit ∘ₗ LinearMap.mulRight k (1 : A) =
    W.counit)] using LinearMap.congr_fun W.left_counit 1

private lemma whaEpsTIdem {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (W : WHA k A) (a y : A) : whaEpsT W (a * whaEpsT W y) = whaEpsT W (a * y) := by
  open Finset in
  obtain ⟨s, h1⟩ := TensorProduct.exists_finset (W.comul 1)
  have he (z) : whaEpsT W z = ∑ p ∈ s, W.counit (p.1 * z) • p.2 := by simp [whaEpsT, h1, map_sum]
  rw [he y, mul_sum, map_sum]; simp_rw [mul_smul_comm, map_smul, he, smul_sum]
  rw [sum_comm]; exact sum_congr rfl fun p _ => by
    have hc := W.counit_mul_right (p.1 * a) 1 y; rw [mul_one, mul_assoc] at hc
    simp [smul_smul, ← sum_smul, hc, h1, map_sum]

private lemma whaEpsTConj {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (W : WHA k A) (a b : A) : whaEpsT W (a * b) = LinearMap.mul' k A
      (TensorProduct.map (LinearMap.mulRight k (whaEpsT W b)) W.antipode (W.comul a)) := by
  open Finset TensorProduct LinearMap Algebra in
  obtain ⟨s1, h1⟩ := exists_finset (W.comul 1)
  have he (z) : whaEpsT W z = ∑ p ∈ s1, W.counit (p.1 * z) • p.2 := by simp [whaEpsT, h1, map_sum]
  have hmT (x) : x * whaEpsT W b = TensorProduct.lid k A ((W.counit ∘ₗ mulRight k b).rTensor A
    (W.comul x)) := by
    obtain ⟨sx, hx⟩ := exists_finset (W.comul x)
    let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A := ∑ q ∈ sx, (TensorProduct.lid k A).toLinearMap ∘ₗ
      TensorProduct.map (W.counit ∘ₗ mulRight k b) ((TensorProduct.lid k A).toLinearMap ∘ₗ
        TensorProduct.map (W.counit ∘ₗ mulLeft k q.1) (mulLeft k q.2))
    refine Eq.trans ?_ ((congrArg F (LinearMap.congr_fun W.coassoc.symm 1)).trans ?_)
    · have hlc : x * whaEpsT W b =
          TensorProduct.lid k A (W.counit.rTensor A (W.comul (x * whaEpsT W b))) :=
        (LinearMap.congr_fun W.left_counit _).symm
      rw [hlc, W.comul_mul, he b, hx, sum_mul, map_sum, map_sum]
      simp only [F, LinearMap.sum_apply]; refine sum_congr rfl fun q _ => ?_
      conv_rhs => arg 2; change W.comul.lTensor A (W.comul 1); rw [h1]
      simp only [map_sum, mul_sum, mul_smul_comm, map_smul, lTensor_tmul, comp_apply,
        LinearEquiv.coe_coe]; refine sum_congr rfl fun p _ => ?_
      obtain ⟨_, hp⟩ := exists_finset (W.comul p.2)
      simp [hp, mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, smul_sum]
    · rw [← mul_one x, W.comul_mul, hx, h1, sum_mul]; simp only [F, LinearMap.sum_apply, mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, map_sum]; refine sum_congr rfl fun q _ => ?_
      conv_lhs => arg 2; change TensorProduct.assoc k A A A (W.comul.rTensor A (W.comul 1)); rw [h1]
      simp only [map_sum, rTensor_tmul, comp_apply, LinearEquiv.coe_coe, lid_tmul, mulRight_apply]
      refine sum_congr rfl fun p _ => ?_; obtain ⟨_, hp⟩ := exists_finset (W.comul p.1)
      simp [W.counit_mul_right q.1 p.1 b, hp, map_sum, sum_tmul, sum_smul, smul_smul, mul_comm]
  let G : A ⊗[k] (A ⊗[k] A) →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ
    TensorProduct.map (W.counit ∘ₗ mulRight k b) (mul' k A ∘ₗ W.antipode.lTensor A)
  obtain ⟨sa, ha⟩ := exists_finset (W.comul a)
  have hca : TensorProduct.assoc k A A A (W.comul.rTensor A (W.comul a)) = W.comul.lTensor A
    (W.comul a) :=
    LinearMap.congr_fun W.coassoc a
  symm; refine (Eq.trans ?_ (congrArg G hca)).trans ?_
  · rw [ha]; simp only [map_sum, map_tmul, mul'_apply, mulRight_apply, rTensor_tmul, hmT]
    refine sum_congr rfl fun q _ => ?_; obtain ⟨_, hq⟩ := exists_finset (W.comul q.1)
    simp [G, hq, map_sum, sum_tmul, sum_mul]
  · rw [ha, he (a * b)]; simp only [G, map_sum, lTensor_tmul, comp_apply, map_tmul, mulRight_apply,
      W.mul_antipode_right, LinearEquiv.coe_coe, lid_tmul]
    refine (sum_congr rfl fun q _ => (by
      rw [h1]; simp [map_sum, smul_sum, smul_smul] :
      _ = ∑ p ∈ s1, (W.counit (q.1 * b) * W.counit (p.1 * q.2)) • p.2)).trans (sum_comm.trans
        (sum_congr rfl fun p _ => ?_))
    simp_rw [← sum_smul, ← mul_assoc, W.counit_mul_right p.1 a b, ha, map_sum]
    exact congrArg (· • p.2) (sum_congr rfl fun _ _ => by simp [mul_comm])

private def whaSimpleUnit {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (W : WHA k A) : Prop :=
  Nontrivial (LinearMap.range (whaEpsT W)) ∧ ∀ S : AddSubgroup (LinearMap.range (whaEpsT W)),
      (∀ (a : A) (z : LinearMap.range (whaEpsT W)), z ∈ S → ⟨whaEpsT W (a * z.1), ⟨_, rfl⟩⟩ ∈ S) →
      (∀ (c : k) (z : LinearMap.range (whaEpsT W)), z ∈ S → c • z ∈ S) → S = ⊥ ∨ S = ⊤

private theorem wha_rigidity_of_char {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (W : WHA k A) (hS : whaSimpleUnit W) (χ : A →ₐ[k] k) :
    W.comul 1 = 1 ⊗ₜ[k] 1 ∧ HasHopf k A := by
  open Finset TensorProduct LinearMap Algebra in
  have _ : Nontrivial A := by obtain ⟨x, y, h⟩ := hS.1; exact ⟨x.1, y.1, fun e => h (Subtype.ext e)⟩
  let φ : A →ₗ[k] k := χ.toLinearMap ∘ₗ whaEpsT W; have hφ1 : φ 1 = 1 := by simp [φ, whaEpsTOne]
  have hφe (x) : φ (whaEpsT W x) = φ x := by simpa [φ] using congrArg χ (whaEpsTIdem W 1 x)
  have hφm (a b) : φ (a * b) = φ a * φ b := by
    obtain ⟨sa, ha⟩ := exists_finset (W.comul a); have h1 := congrArg χ (whaEpsTConj W a b)
    have h2 : ∑ q ∈ sa, χ q.1 * χ (W.antipode q.2) = χ (whaEpsT W a) := by
      simpa [whaEpsT, ha, map_sum, map_mul] using congrArg χ (W.mul_antipode_right a)
    simp only [ha, map_sum, map_tmul, mul'_apply, mulRight_apply, map_mul] at h1
    change χ (whaEpsT W (a * b)) = χ (whaEpsT W a) * χ (whaEpsT W b)
    rw [h1, ← h2, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  let K := (φ.comp (range (whaEpsT W)).subtype).toAddMonoidHom.ker
  have hKb : K = ⊥ := (hS.2 K
    (fun a z (hz : φ z.1 = 0) => by change φ (whaEpsT W _) = 0; rw [hφe, hφm, hz, mul_zero])
    fun c z (hz : φ z.1 = 0) => by change φ (c • z.1) = 0; rw [map_smul, hz, smul_zero]
    ).resolve_right fun ht => one_ne_zero <| hφ1.symm.trans
      (by have h : (⟨1, 1, whaEpsTOne W⟩ : range (whaEpsT W)) ∈ K := by
            rw [ht]; exact AddSubgroup.mem_top _
          exact h)
  have heT (x) : whaEpsT W x = φ x • 1 := by
    have hm : (⟨whaEpsT W x, x, rfl⟩ - φ x • ⟨1, 1, whaEpsTOne W⟩ : range (whaEpsT W)) ∈ K := by
      change φ (whaEpsT W x - φ x • 1) = 0
      rw [map_sub, hφe, map_smul, hφ1, smul_eq_mul, mul_one, sub_self]
    rw [hKb] at hm; exact sub_eq_zero.mp (congrArg Subtype.val (AddSubgroup.mem_bot.mp hm))
  obtain ⟨s1, h1⟩ := exists_finset (W.comul 1)
  have hw : W.comul 1 = (∑ p ∈ s1, φ p.2 • p.1) ⊗ₜ[k] 1 := by
    have hlc (x) : TensorProduct.lid k A (W.counit.rTensor A (W.comul x)) = x :=
      LinearMap.congr_fun W.left_counit x
    have hc := congrArg (((TensorProduct.lid k A).toLinearMap ∘ₗ W.counit.rTensor A).lTensor A)
      W.comul_one_right
    simp only [h1, sum_tmul, tmul_sum, map_sum, assoc_tmul, sum_mul, mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, lTensor_tmul, comp_apply,
      LinearEquiv.coe_coe, hlc] at hc
    have hid : ∑ p ∈ s1, p.1 ⊗ₜ[k] whaEpsT W p.2 = ∑ p ∈ s1, p.1 ⊗ₜ[k] p.2 :=
      (sum_congr rfl fun p _ => by simp [whaEpsT, h1, map_sum, tmul_sum]).trans hc
    rw [h1, ← hid]; simp [heT, tmul_smul, smul_tmul', sum_tmul]
  have hrc : W.counit 1 • ∑ p ∈ s1, φ p.2 • p.1 = 1 := by
    simpa [hw] using LinearMap.congr_fun W.right_counit 1
  have he0 : W.counit 1 ≠ 0 := fun h => one_ne_zero (α := A) (by simpa [h] using hrc.symm)
  have hd0 : W.comul 1 = (W.counit 1)⁻¹ • (1 ⊗ₜ[k] 1) := by
    rw [hw, smul_tmul', ← one_smul k (∑ _ ∈ s1, _), ← inv_mul_cancel₀ he0, mul_smul, hrc]
  have he1 : W.counit 1 = 1 := by
    have h := congrArg ((TensorProduct.lid k A).toLinearMap ∘ₗ W.counit.rTensor A) (mul_one (1 : A)
      ▸ W.comul_mul
      1 1)
    simp only [hd0, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_smul,
      comp_apply, rTensor_tmul, LinearEquiv.coe_coe, lid_tmul, smul_smul, mul_assoc,
      inv_mul_cancel₀ he0, mul_one] at h
    exact inv_eq_one.mp (smul_left_injective k (one_ne_zero (α := A)) h.symm)
  have hd1 : W.comul 1 = 1 ⊗ₜ[k] 1 := by simpa [he1] using hd0
  let _ : Bialgebra k A :=
    { comul := W.comul, counit := W.counit, coassoc := W.coassoc, counit_one := he1,
      comul_one := hd1
      rTensor_counit_comp_comul := ext fun x => by
        simpa using congrArg (TensorProduct.lid k A).symm (LinearMap.congr_fun W.left_counit x)
      lTensor_counit_comp_comul := ext fun x => by
        simpa using congrArg (TensorProduct.rid k A).symm (LinearMap.congr_fun W.right_counit x)
      mul_compr₂_counit := ext₂ fun a b => by simpa [hd1] using W.counit_mul_left a 1 b
      mul_compr₂_comul := ext₂ W.comul_mul }
  exact ⟨hd1, ⟨{ antipode := W.antipode
                 mul_antipode_rTensor_comul := ext fun x => by
                   change mul' k A (W.antipode.rTensor A (W.comul x)) = algebraMap k A (W.counit x)
                   simpa [hd1, algebraMap_eq_smul_one] using W.mul_antipode_left x
                 mul_antipode_lTensor_comul := ext fun x => by
                   change mul' k A (W.antipode.lTensor A (W.comul x)) = algebraMap k A (W.counit x)
                   simpa [hd1, algebraMap_eq_smul_one] using W.mul_antipode_right x }, rfl⟩⟩

private noncomputable def whaOfHopf {k : Type u} {A : Type v} [Field k] [Ring A]
    {instA : Algebra k A} [Nontrivial A] (H : HopfAlgebra k A) (hA : H.toAlgebra = instA) :
    {W : @WHA k A _ _ instA // @whaSimpleUnit k A _ _ instA W} := by
  open Finset TensorProduct LinearMap Coalgebra Bialgebra HopfAlgebra Algebra in
  subst hA; let _ := H; have h1 : comul (R := k) (1 : A) = 1 ⊗ₜ[k] 1 := comul_one
  have hcm (x y z : A) : counit (R := k) (x * y * z) =
      mul' k k (TensorProduct.map (counit ∘ₗ mulLeft k x) (counit ∘ₗ mulRight k z) (comul y)) := by
    obtain ⟨sy, hy⟩ := exists_finset (comul (R := k) y)
    have hly : y = ∑ p ∈ sy, counit (R := k) p.1 • p.2 := by
      simpa [hy, map_sum] using congrArg (TensorProduct.lid k A) (rTensor_counit_comul (R :=
        k) y).symm
    conv_lhs => rw [hly]
    simp only [hy, mul_sum, sum_mul, map_sum, map_smul, map_tmul, comp_apply, mulLeft_apply,
      mulRight_apply, mul'_apply, counit_mul, smul_eq_mul]; exact sum_congr rfl fun _ _ => by ring
  let W : WHA k A :=
    { comul := comul (R := k), counit := counit (R := k), antipode := antipode k, coassoc := coassoc
      left_counit := ext fun _ => by simp, right_counit := ext fun _ => by simp
      comul_mul := comul_mul
      comul_one_left := by simp [h1, Algebra.TensorProduct.tmul_mul_tmul]
      comul_one_right := by simp [h1, Algebra.TensorProduct.tmul_mul_tmul]
      counit_mul_left := hcm
      counit_mul_right := fun x y z => (hcm x y z).trans <| TensorProduct.inductionOn
        (comul (R := k) y) (fun _ _ => by simp [counit_mul]; ring)
        fun _ _ a b => by simp [a, b]
      mul_antipode_right := fun _ => by simp [h1, algebraMap_eq_smul_one]
      mul_antipode_left := fun _ => by simp [h1, algebraMap_eq_smul_one]
      antipode_triple := fun x => by
        obtain ⟨sx, hx⟩ := exists_finset (comul (R := k) x)
        have hrx : antipode k x = ∑ p ∈ sx, counit (R := k) p.2 • antipode k p.1 := by
          simpa [hx, map_sum,
            map_smul] using congrArg (fun t => antipode k (TensorProduct.rid k A t))
            (lTensor_counit_comul (R := k) x).symm
        rw [hrx, hx]
        simp only [map_sum, lTensor_tmul]; refine sum_congr rfl fun p _ => ?_
        obtain ⟨sg, hg⟩ := exists_finset (comul (R := k) p.2)
        have hr : ∑ q ∈ sg, q.1 * antipode k q.2 = counit (R := k) p.2 • 1 := by
          simpa [hg, map_sum, algebraMap_eq_smul_one] using
            LinearMap.congr_fun (mul_antipode_lTensor_comul (R := k) (A := A)) p.2
        simp [hg, map_sum, tmul_sum, mul_assoc, ← mul_sum, hr] }
  have heT (x) : whaEpsT W x = counit (R := k) x • 1 := by simp [whaEpsT, W, h1]
  refine ⟨W, ⟨⟨⟨1, 1, whaEpsTOne W⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩,
    fun K _ hsm => or_iff_not_imp_left.mpr fun h0 => eq_top_iff.mpr fun ⟨_, b, hb⟩ _ => ?_⟩⟩
  obtain ⟨⟨_, a, ha⟩, hw, hwn⟩ : ∃ w ∈ K, w ≠ 0 := by_contra fun h =>
    h0 (eq_bot_iff.mpr fun w hw => by_contra fun hn => h ⟨w, hw, hn⟩)
  have hca : counit (R := k) a ≠ 0 := fun h => hwn (Subtype.ext (by simp [← ha, heT, h]))
  convert hsm (counit (R := k) b * (counit (R := k) a)⁻¹) _ hw using 1
  exact Subtype.ext (by simp [← ha, ← hb, heT, smul_smul, mul_assoc, inv_mul_cancel₀ hca])

private noncomputable def multiMatPairGroupoidWHA (k : Type u) [CommRing k] {r : ℕ}
    (d : Fin r → ℕ) : {W : WHA k (MultiMat k d) // W.antipode ∘ₗ W.antipode = LinearMap.id} := by
  open Finset TensorProduct LinearMap Algebra in
  have hEa (i) (p q a b : Fin (d i)) : mmEU (k := k) i p q i a b = if p = a ∧ q = b then 1 else 0 :=
    by rw [mmEU_apply_same, Matrix.single_apply]
  have hEne {i j} (h : i ≠ j) (p q a b) : mmEU (k := k) (d := d) i p q * mmEU j a b = 0 :=
    funext fun l => if hl : l = i then by subst hl; simp [mmEU_apply_ne h]
      else by simp [mmEU_apply_ne hl]
  have hEx (x : MultiMat k d) (j a b) : mmEU j a b * x = ∑ v, x j b v • mmEU j a v := by
    conv_lhs => rw [mm_eq_sum_mmEU x]
    simp only [mul_sum, mul_smul_comm]
    rw [sum_eq_single j (fun _ _ h => by simp [hEne h.symm]) (by simp),
      sum_eq_single b (fun _ _ h => by simp [mmEU_mul_same, h.symm]) (by simp)];
        simp [mmEU_mul_same]
  have hsE {V : Type u} [AddCommGroup V] [Module k V] (f : ∀ i, Fin (d i) → Fin (d i) → V) (i p q) :
      (∑ j, ∑ a, ∑ b, mmEU (k := k) i p q j a b • f j a b) = f i p q := by
    rw [sum_eq_single i (fun _ _ h => by simp [mmEU_apply_ne h]) (by simp),
      sum_eq_single p (fun _ _ h => by simp [hEa, h.symm]) (by simp),
      sum_eq_single q (fun _ _ h => by simp [hEa, h.symm]) (by simp)]; simp [hEa]
  let cm : MultiMat k d →ₗ[k] MultiMat k d ⊗[k] MultiMat k d :=
    ⟨⟨fun M => ∑ i, ∑ p, ∑ q, M i p q • (mmEU i p q ⊗ₜ[k] mmEU i p q),
      fun _ _ => by simp [add_smul, sum_add_distrib]⟩, fun _ _ => by simp [smul_smul, smul_sum]⟩
  let cu : MultiMat k d →ₗ[k] k :=
    ⟨⟨fun M => ∑ i, ∑ p, ∑ q, M i p q, fun _ _ => by simp [sum_add_distrib]⟩,
      fun _ _ => by simp [mul_sum]⟩
  let an : MultiMat k d →ₗ[k] MultiMat k d := ⟨⟨fun M i => (M i).transpose, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩
  have hcm (i p q) : cm (mmEU i p q) = mmEU i p q ⊗ₜ[k] mmEU i p q := hsE _ i p q
  have hcu (i p q) : cu (mmEU i p q) = 1 := by simpa [cu] using hsE (fun _ _ _ => (1 : k)) i p q
  have han (i p q) : an (mmEU i p q) = mmEU i q p := funext fun j => Matrix.ext fun a b =>
    if h : j = i then by subst h; change mmEU j p q j b a = mmEU j q p j a b; simp [hEa, and_comm]
    else by change mmEU i p q j b a = mmEU i q p j a b; simp [mmEU_apply_ne h]
  have hcm1 : cm 1 = ∑ i, ∑ p, mmEU i p p ⊗ₜ[k] mmEU i p p := by
    rw [(funext fun i => Matrix.ext fun a b => by
      simp only [Pi.one_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply]
      rw [sum_eq_single i (fun _ _ h => by simp [mmEU_apply_ne h.symm]) (by simp),
        sum_eq_single a (fun _ _ h => by simp [hEa, h]) (by simp)]; simp [hEa] :
      (1 : MultiMat k d) = ∑ i, ∑ p, mmEU i p p)]; simp [map_sum, hcm]
  have heq {V : Type u} [AddCommGroup V] [Module k V] (f g : MultiMat k d →ₗ[k] V)
      (h : ∀ i p q, f (mmEU i p q) = g (mmEU i p q)) (x) : f x = g x := by
    (conv_lhs => rw [mm_eq_sum_mmEU x]); (conv_rhs => rw [mm_eq_sum_mmEU x]); simp [map_sum, h]
  have hcb (x z j a b) : cu (x * mmEU j a b * z) = cu (x * mmEU j a b) * cu (mmEU j a b * z) := by
    simp [mm_mul_mmEU, hEx, sum_mul, map_sum, hcu]
  exact ⟨{
    comul := cm, counit := cu, antipode := an
    coassoc := ext <| heq _ _ fun _ _ _ => by simp [hcm]
    left_counit := ext <| heq _ _ fun _ _ _ => by simp [hcm, hcu]
    right_counit := ext <| heq _ _ fun _ _ _ => by simp [hcm, hcu]
    comul_mul := fun x => heq (cm ∘ₗ mulLeft k x) (mulLeft k (cm x) ∘ₗ cm) fun j a b =>
      heq (cm ∘ₗ mulRight k (mmEU j a b)) (mulRight k (cm (mmEU j a b)) ∘ₗ cm) (fun i p q => by
        dsimp; by_cases h : i = j
        · subst h; simp only [hcm, Algebra.TensorProduct.tmul_mul_tmul, mmEU_mul_same]
          split_ifs <;> simp [hcm]
        · simp [hcm, Algebra.TensorProduct.tmul_mul_tmul, hEne h]) x
    comul_one_left := by
      simp only [hcm1, map_sum, hcm, sum_tmul, tmul_sum, assoc_tmul, lTensor_tmul, sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
      simp only [mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [sum_eq_single i (fun _ _ h => by simp [hEne h.symm]) (by simp),
        sum_eq_single p (fun _ _ h => by simp [mmEU_mul_same, h.symm]) (by simp)]
      simp [mmEU_mul_same]
    comul_one_right := by
      simp only [hcm1, map_sum, hcm, sum_tmul, tmul_sum, assoc_tmul, lTensor_tmul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
      simp only [sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [sum_eq_single i (fun _ _ h => by simp [hEne h]) (by simp),
        sum_eq_single p (fun _ _ h => by simp [mmEU_mul_same, h]) (by simp)]; simp [mmEU_mul_same]
    counit_mul_left := fun x y z => heq (cu ∘ₗ mulRight k z ∘ₗ mulLeft k x)
      (mul' k k ∘ₗ TensorProduct.map (cu ∘ₗ mulLeft k x) (cu ∘ₗ mulRight k z) ∘ₗ cm)
      (fun _ _ _ => by simp [hcm, hcb]) y
    counit_mul_right := fun x y z => heq (cu ∘ₗ mulRight k z ∘ₗ mulLeft k x)
      (mul' k k ∘ₗ TensorProduct.map (cu ∘ₗ mulRight k z) (cu ∘ₗ mulLeft k x) ∘ₗ cm)
      (fun _ _ _ => by
        change cu _ = mul' k k (TensorProduct.map _ _ (cm _))
        simp only [hcm, hcb, map_tmul, comp_apply, mulLeft_apply, mulRight_apply, mul'_apply]
        ring) y
    mul_antipode_right := fun x => by
      rw [hcm1]; (conv_lhs => rw [mm_eq_sum_mmEU x]); simp only [map_sum, map_smul, hcm, han,
        lTensor_tmul, rTensor_tmul, mul'_apply, comp_apply, mulRight_apply, lid_tmul,
        mmEU_mul_same, ↓reduceIte]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [hEx, map_sum, hcu, sum_smul]
    mul_antipode_left := fun x => by
      rw [hcm1]; (conv_lhs => rw [mm_eq_sum_mmEU x]); simp only [map_sum, map_smul, hcm, han,
        rTensor_tmul, lTensor_tmul, mul'_apply, comp_apply, mulLeft_apply, rid_tmul,
        mmEU_mul_same, ↓reduceIte]; exact sum_congr rfl fun _ _ => sum_comm.trans
          (sum_congr rfl fun _ _ => by simp [mm_mul_mmEU, map_sum, hcu, sum_smul])
    antipode_triple := fun x => by
      (conv_lhs => rw [mm_eq_sum_mmEU x]); (conv_rhs => rw [mm_eq_sum_mmEU x])
      simp [map_sum, map_smul, hcm, han, mmEU_mul_same] },
    ext <| heq _ _ fun _ _ _ => by simp [han]⟩

private def whaTransport {k : Type u} {A : Type v} {B : Type w} [CommRing k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) (W : WHA k A) :
    {W' : WHA k B // (whaSimpleUnit W → whaSimpleUnit W') ∧
      (W.antipode ∘ₗ W.antipode = LinearMap.id → W'.antipode ∘ₗ W'.antipode = LinearMap.id)} := by
  open Finset TensorProduct LinearMap Algebra in
  let e2 : A ⊗[k] A ≃ₐ[k] B ⊗[k] B := Algebra.TensorProduct.congr e e
  let e3 : A ⊗[k] (A ⊗[k] A) ≃ₐ[k] B ⊗[k] (B ⊗[k] B) := Algebra.TensorProduct.congr e e2
  let cm := e2.toLinearMap ∘ₗ W.comul ∘ₗ e.symm.toLinearMap
  let S := e.toLinearMap ∘ₗ W.antipode ∘ₗ e.symm.toLinearMap
  have he2 (u v) : e2 (u ⊗ₜ[k] v) = e u ⊗ₜ[k] e v := rfl
  have he3 (u v) : e3 (u ⊗ₜ[k] v) = e u ⊗ₜ[k] e2 v := rfl
  have hlT (t) : cm.lTensor B (e2 t) = e3 (W.comul.lTensor A t) := TensorProduct.inductionOn t
    (fun a b => by
      change e a ⊗ₜ[k] e2 (W.comul (e.symm (e b))) = e a ⊗ₜ[k] e2 (W.comul b); rw
        [e.symm_apply_apply])
    fun _ _ a b => by simp [map_add, a, b]
  have hc1 : TensorProduct.assoc k B B B (e2 (W.comul 1) ⊗ₜ[k] 1) =
      e3 (TensorProduct.assoc k A A A (W.comul 1 ⊗ₜ[k] 1)) ∧
      ((1 : B) ⊗ₜ[k] e2 (W.comul 1)) = e3 (1 ⊗ₜ[k] W.comul 1) :=
    ⟨TensorProduct.inductionOn (W.comul 1) (fun u v => by
        change e u ⊗ₜ[k] (e v ⊗ₜ[k] 1) = e u ⊗ₜ[k] (e v ⊗ₜ[k] e 1); rw [map_one])
      fun _ _ a b => by simp [map_add, add_tmul, a, b], by simp [e3]⟩
  let W' : WHA k B :=
    { comul := cm, counit := W.counit ∘ₗ e.symm.toLinearMap, antipode := S
      coassoc := ext fun b => by
        obtain ⟨_, hb⟩ := exists_finset (W.comul (e.symm b))
        dsimp only [comp_apply, cm, AlgEquiv.toLinearMap_apply]
        have hca : TensorProduct.assoc k A A A (W.comul.rTensor A (W.comul (e.symm b))) =
          W.comul.lTensor A (W.comul (e.symm b)) := LinearMap.congr_fun W.coassoc _
        rw [hlT, ← hca, hb]; simp only [map_sum, he2, rTensor_tmul, comp_apply,
          AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
        refine sum_congr rfl fun p _ => ?_; obtain ⟨_, hp⟩ := exists_finset (W.comul p.1)
        simp [hp, map_sum, e2, e3, sum_tmul]
      left_counit := ext fun b => by obtain ⟨_, h⟩ := exists_finset (W.comul (e.symm b)); simpa
        [cm, e2, h, map_sum, map_smul] using congrArg e (LinearMap.congr_fun W.left_counit (e.symm
          b))
      right_counit := ext fun b => by obtain ⟨_, h⟩ := exists_finset (W.comul (e.symm b)); simpa
        [cm, e2, h, map_sum, map_smul] using congrArg e (LinearMap.congr_fun W.right_counit (e.symm
          b))
      comul_mul := fun _ _ => by simp [cm, map_mul, W.comul_mul]
      comul_one_left := by simp [cm, hlT, hc1, ← map_mul, W.comul_one_left]
      comul_one_right := by simp [cm, hlT, hc1, ← map_mul, W.comul_one_right]
      counit_mul_left := fun x y z => by obtain ⟨_, h⟩ := exists_finset (W.comul (e.symm y)); simpa
        [cm, e2, h, map_mul, map_sum] using W.counit_mul_left (e.symm x) (e.symm y) (e.symm z)
      counit_mul_right := fun x y z => by obtain ⟨_, h⟩ := exists_finset (W.comul (e.symm y)); simpa
        [cm, e2, h, map_mul, map_sum] using W.counit_mul_right (e.symm x) (e.symm y) (e.symm z)
      mul_antipode_right := fun x => by
        obtain ⟨_, h1⟩ := exists_finset (W.comul 1); obtain ⟨_,
          hx⟩ := exists_finset (W.comul (e.symm x))
        simpa [cm, S, e2, hx, h1, map_sum, map_mul,
          map_smul] using congrArg e (W.mul_antipode_right (e.symm x))
      mul_antipode_left := fun x => by
        obtain ⟨_, h1⟩ := exists_finset (W.comul 1); obtain ⟨_,
          hx⟩ := exists_finset (W.comul (e.symm x))
        simpa [cm, S, e2, hx, h1, map_sum, map_mul,
          map_smul] using congrArg e (W.mul_antipode_left (e.symm x))
      antipode_triple := fun x => by
        obtain ⟨_, hx⟩ := exists_finset (W.comul (e.symm x))
        dsimp only [cm, comp_apply, AlgEquiv.toLinearMap_apply]; rw [hlT]
        change _ = e (W.antipode (e.symm x)); rw [← W.antipode_triple (e.symm x), hx]
        simp only [map_sum, lTensor_tmul, he3]
        refine sum_congr rfl fun p _ => ?_; obtain ⟨_, hg⟩ := exists_finset (W.comul p.2)
        simp [S, hg, map_sum, e2, tmul_sum, map_mul] }
  have heT (a) : whaEpsT W' (e a) = e (whaEpsT W a) := by
    obtain ⟨_, h1⟩ := exists_finset (W.comul 1)
    simp [whaEpsT, W', cm, e2, h1, map_sum, map_smul, map_mul]
  let er : range (whaEpsT W) →+ range (whaEpsT W') :=
    ⟨⟨fun z => ⟨e z.1, let ⟨a, h⟩ := z.2; ⟨e a, (heT a).trans (h ▸ rfl)⟩⟩,
      Subtype.ext e.map_zero⟩, fun _ _ => Subtype.ext (map_add e ..)⟩
  have hsj : Function.Surjective er := fun ⟨w, b, h⟩ =>
    ⟨⟨e.symm w, e.symm b, e.injective (by simp [← heT, h])⟩, Subtype.ext (by simp [er])⟩
  refine ⟨W', ⟨fun ⟨hnt, hmin⟩ => ⟨@Function.Injective.nontrivial _ _ hnt er
    fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun K hm hs =>
      (hmin (K.comap er) (fun a z (hz : er z ∈ K) => by
          have he : er ⟨whaEpsT W (a * z.1), _, rfl⟩ = ⟨whaEpsT W' (e a * (er z).1), _, rfl⟩ :=
            Subtype.ext (by change e (whaEpsT W (a * z.1)) = _; rw [← heT, map_mul]; rfl)
          exact (he.symm ▸ hm (e a) (er z) hz : er _ ∈ K))
        fun c z (hz : er z ∈ K) => by
          have he : er (c • z) = c • er z := Subtype.ext (map_smul e c z.1)
          exact (he.symm ▸ hs c (er z) hz : er _ ∈ K)).imp
        (fun hb => eq_bot_iff.mpr fun w hw => by
          obtain ⟨z, rfl⟩ := hsj w
          have hz : z ∈ (⊥ : AddSubgroup (range (whaEpsT W))) := hb ▸ (hw : z ∈ K.comap er)
          rw [AddSubgroup.mem_bot.mp hz, map_zero]; exact zero_mem ⊥)
        fun ht => eq_top_iff.mpr fun w _ => by
          obtain ⟨z, rfl⟩ := hsj w
          have hz : z ∈ K.comap er := ht.symm ▸ AddSubgroup.mem_top z; exact hz⟩,
    fun hi => ext fun b => by simpa [W', S] using congrArg e (LinearMap.congr_fun hi (e.symm b))⟩⟩

private structure VTable (r : ℕ) where
  X : Fin r → Fin r → ℂ
  z : Fin r → ℝ
  K : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  z_pos : ∀ v, 0 < z v
  one_row : ∀ v, X one v = 1
  dual_row : ∀ u v, X (dual u) v = star (X u v)
  col_orth : ∀ v w, ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0
  verlinde : ∀ a b c, (K a b c : ℂ) = ∑ v, X a v * X b v * star (X c v) / (z v : ℂ)

private lemma rowOrthOfCol {r : ℕ} {X : Fin r → Fin r → ℂ} {z : Fin r → ℝ} (hz : ∀ v, 0 < z v)
    (hcol : ∀ v w, ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0) (a b : Fin r) :
    ∑ v, X a v * star (X b v) / (z v : ℂ) = if a = b then 1 else 0 := by
  have h : Matrix.of (fun w u => star (X u w)) * Matrix.of (fun u v => X u v / (z v : ℂ)) = 1 :=
    Matrix.ext fun w v => by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_congr rfl fun _ _ => by rw [mul_comm, div_mul_eq_mul_div]]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hcol, ← div_eq_mul_inv]
      rcases eq_or_ne w v with rfl | h
      exacts [by simp [Complex.ofReal_ne_zero.mpr (hz w).ne'], by simp [h, h.symm]]
  simpa [Matrix.mul_apply, div_mul_eq_mul_div, Matrix.one_apply] using
    congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) (mul_eq_one_comm.mp h)

private lemma vTable_row_orth {r : ℕ} (T : VTable r) (a b : Fin r) :
    ∑ v, T.X a v * star (T.X b v) / (T.z v : ℂ) = if a = b then 1 else 0 :=
  rowOrthOfCol T.z_pos T.col_orth a b

private lemma vTableCharMul {r : ℕ} (T : VTable r) (a b v : Fin r) :
    ∑ c, (T.K a b c : ℂ) * T.X c v = T.X a v * T.X b v := by
  open Finset in
  simp_rw [T.verlinde, sum_mul]; rw [sum_comm]
  trans ∑ w, T.X a w * T.X b w * ((∑ c, T.X c v * star (T.X c w)) / (T.z w : ℂ))
  · exact sum_congr rfl fun _ _ => by
      simp_rw [div_eq_mul_inv, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [T.col_orth]; rw [sum_eq_single v (fun _ _ h => by simp [h.symm]) (by simp)]
  simp [Complex.ofReal_ne_zero.mpr (T.z_pos v).ne']

private lemma vTableOfMul {r : ℕ} {X : Fin r → Fin r → ℂ} {z : Fin r → ℝ}
    {K : Fin r → Fin r → Fin r → ℕ} (hz : ∀ v, 0 < z v)
    (hc : ∀ v w, ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0)
    (hm : ∀ a b v, ∑ c, (K a b c : ℂ) * X c v = X a v * X b v) (a b c : Fin r) :
    (K a b c : ℂ) = ∑ v, X a v * X b v * star (X c v) / (z v : ℂ) := by
  open Finset in
  simp_rw [← hm a b, sum_mul, div_eq_mul_inv, sum_mul]; rw [sum_comm]
  simp_rw [← div_eq_mul_inv, fun d v => (by ring : (K a b d : ℂ) * X d v * star (X c v) / z v =
    K a b d * (X d v * star (X c v) / z v)), ← mul_sum, rowOrthOfCol hz hc]; simp

private def vTableFRing {r : ℕ} (T : VTable r) :
    {F : FRing r // F.mul = T.K ∧ F.one = T.one ∧ F.dual = T.dual ∧
      (∀ a b c, F.mul a b c = F.mul b a c) ∧
      ∀ (d : Fin r → ℕ) (v₀ : Fin r), (∀ u, T.X u v₀ = (d u : ℂ)) → FRingDimPres d F} := by
  open Finset in
  have h1m (i m) : T.K T.one i m = if m = i then 1 else 0 := Nat.cast_inj (R := ℂ).mp
    (by simp only [T.verlinde, T.one_row, one_mul, vTable_row_orth]; split_ifs <;> simp_all)
  have hcm (a b c) : T.K a b c = T.K b a c := Nat.cast_inj (R := ℂ).mp
    (by simp only [T.verlinde]; exact sum_congr rfl fun _ _ => by ring)
  have h3 (i j l m) : (∑ s, (T.K i j s : ℂ) * T.K s l m) =
      ∑ v, T.X i v * T.X j v * T.X l v * star (T.X m v) / (T.z v : ℂ) := by
    simp_rw [T.verlinde _ l m, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
    simp_rw [← vTableCharMul T i j v, sum_mul, div_eq_mul_inv, sum_mul];
      exact sum_congr rfl fun _ _ => by ring
  have hdr (i j) : T.K i (T.dual j) T.one = if i = j then 1 else 0 := Nat.cast_inj (R := ℂ).mp
    (by simp only [T.verlinde, T.dual_row, T.one_row, star_one, mul_one, vTable_row_orth]
        split_ifs <;> simp)
  exact ⟨{ mul := T.K, one := T.one, dual := T.dual, one_mul := h1m
           mul_one := fun i m => (hcm i T.one m).trans (h1m i m)
           mul_assoc := fun i j l m => Nat.cast_inj (R := ℂ).mp <| by
             have hr : (∑ s, (T.K i s m : ℂ) * T.K j l s) = ∑ s, (T.K j l s : ℂ) * T.K s i m :=
               sum_congr rfl fun s _ => by rw [hcm i s m, mul_comm]
             push_cast; rw [h3, hr, h3]
             exact sum_congr rfl fun _ _ => by ring
           dual_invol := fun i => by
             have h := T.verlinde T.one (T.dual (T.dual i)) i
             simp only [h1m, T.one_row, T.dual_row, one_mul, star_star, vTable_row_orth,
               ↓reduceIte] at h
             split_ifs at h with hi; exacts [hi.symm, by norm_num at h]
           dual_left := fun i j => (hcm _ j _).trans ((hdr j i).trans (by simp [eq_comm]))
           dual_right := hdr }, rfl, rfl, rfl, hcm, fun _ v₀ hv =>
    ⟨Nat.cast_inj (R := ℂ).mp (by simpa [hv] using T.one_row v₀),
     fun u => Nat.cast_inj (R := ℂ).mp (by simpa [hv] using T.dual_row u v₀),
     fun a b => Nat.cast_inj (R := ℂ).mp (by simpa [hv] using vTableCharMul T a b v₀)⟩⟩

private def f5X : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, -1, 1, -1, 1, 1, -1], ![2, 2, 0, 2, 0, -1, -1, 0],
    ![3, 3, 1, -1, 1, 0, 0, -1], ![3, 3, -1, -1, -1, 0, 0, 1], ![4, -1, 2, 0, -1, -1, 1, 0],
    ![4, -1, -2, 0, 1, -1, 1, 0], ![8, -2, 0, 0, 0, 1, -1, 0]]

private def f5Z : Fin 8 → ℕ := ![120, 30, 12, 8, 6, 6, 6, 4]

private def f5S (i j l : Fin 8) : ℤ :=
  let f (a : Fin 8) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := match a.1 with
    | 0 => (1, 1, 1, 1, 1, 1, 1, 1) | 1 => (1, 1, -1, 1, -1, 1, 1, -1)
    | 2 => (2, 2, 0, 2, 0, -1, -1, 0) | 3 => (3, 3, 1, -1, 1, 0, 0, -1)
    | 4 => (3, 3, -1, -1, -1, 0, 0, 1) | 5 => (4, -1, 2, 0, -1, -1, 1, 0)
    | 6 => (4, -1, -2, 0, 1, -1, 1, 0) | _ => (8, -2, 0, 0, 0, 1, -1, 0)
  match f i, f j, f l with
  | (a0, a1, a2, a3, a4, a5, a6, a7), (b0, b1, b2, b3, b4, b5, b6, b7),
    (c0, c1, c2, c3, c4, c5, c6, c7) =>
    a0 * b0 * c0 + 4 * (a1 * b1 * c1) + 10 * (a2 * b2 * c2) + 15 * (a3 * b3 * c3) +
      20 * (a4 * b4 * c4 + a5 * b5 * c5 + a6 * b6 * c6) + 30 * (a7 * b7 * c7)

private lemma f5S_ok (n : Fin 8) : ∀ j l : Fin 8, n ≤ j → j ≤ l →
    120 * (((f5S n j l / 120).toNat : ℕ) : ℤ) = f5S n j l := by
  have q (a b c : Fin 8) (h : 120 * (((f5S a b c / 120).toNat : ℕ) : ℤ) = f5S a b c) := h
  fin_cases n <;> intro j l u v <;> fin_cases j <;>
    first | exact absurd (Fin.le_def.mp u) (by omega) |
      (fin_cases l <;> first | exact absurd (Fin.le_def.mp v) (by omega) | exact q _ _ _ rfl)

private def f5K (a b c : Fin 8) : ℕ := (f5S a b c / 120).toNat

private noncomputable def f5VTable : VTable 8 where
  X u v := (f5X u v : ℂ)
  z v := (f5Z v : ℝ)
  K := f5K
  one := 0
  dual := id
  z_pos v := Nat.cast_pos.mpr (by fin_cases v <;> simp [f5Z])
  one_row v := by fin_cases v <;> simp [f5X]
  dual_row _ _ := by simp
  col_orth v w := by
    simpa [apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ))
      (by rw [Fin.sum_univ_eight]; fin_cases v <;> fin_cases w <;> rfl :
        ∑ u, f5X u v * f5X u w = if v = w then (f5Z v : ℤ) else 0)
  verlinde a b c := by
    have h1 (i j l) : f5S i j l = f5S j i l := by dsimp only [f5S]; ring
    have h2 (i j l) : f5S i j l = f5S i l j := by dsimp only [f5S]; ring
    have ho (i j l) (u : i ≤ j) (v : i ≤ l) :
        120 * (((f5S i j l / 120).toNat : ℕ) : ℤ) = f5S i j l :=
      (le_total j l).elim (f5S_ok i j l u) fun r => h2 i j l ▸ f5S_ok i l j v r
    have hS : ∑ v, ((120 / f5Z v : ℕ) : ℤ) * f5X a v * f5X b v * f5X c v = f5S a b c := by
      have hf (u : Fin 8) : (f5X u 0, f5X u 1, f5X u 2, f5X u 3, f5X u 4, f5X u 5, f5X u 6,
          f5X u 7) = match u.1 with
        | 0 => (1, 1, 1, 1, 1, 1, 1, 1) | 1 => (1, 1, -1, 1, -1, 1, 1, -1)
        | 2 => (2, 2, 0, 2, 0, -1, -1, 0) | 3 => (3, 3, 1, -1, 1, 0, 0, -1)
        | 4 => (3, 3, -1, -1, -1, 0, 0, 1) | 5 => (4, -1, 2, 0, -1, -1, 1, 0)
        | 6 => (4, -1, -2, 0, 1, -1, 1, 0) | _ => (8, -2, 0, 0, 0, 1, -1, 0) := by
        fin_cases u <;> rfl
      rw [Fin.sum_univ_eight]; dsimp only [f5S]; rw [← hf a, ← hf b, ← hf c]
      simp only [f5Z, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat]; ring
    have hex : 120 * (f5K a b c : ℤ) =
        ∑ v, ((120 / f5Z v : ℕ) : ℤ) * f5X a v * f5X b v * f5X c v := by
      rw [hS]; dsimp only [f5K]
      rcases le_total a b with u | u <;> rcases le_total a c with v | v
      exacts [ho a b c u v, h2 a b c ▸ h1 a c b ▸ ho c a b v (v.trans u),
        h1 a b c ▸ ho b a c u (u.trans v), (le_total b c).elim
          (fun r => h1 a b c ▸ ho b a c u r) fun r => h2 a b c ▸ h1 a c b ▸ ho c a b v r]
    have h := congrArg (fun n : ℤ => (n : ℂ) / 120) hex
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum,
      mul_div_cancel_left₀ _ (by norm_num : (120 : ℂ) ≠ 0)] at h
    rw [h, div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
    simp only [star_intCast, div_eq_mul_inv]
    linear_combination (f5X a v * f5X b v * f5X c v : ℂ) *
      (by fin_cases v <;> norm_num [f5Z] : ((120 / f5Z v : ℕ) : ℂ) * (120 : ℂ)⁻¹ = (f5Z v : ℂ)⁻¹)

private noncomputable def su2Theta (m : ℕ) (v : Fin (m + 1)) : ℝ :=
  Real.pi * ((v.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)

private lemma su2SinPos (m : ℕ) (v : Fin (m + 1)) : 0 < Real.sin (su2Theta m v) :=
  Real.sin_pos_of_pos_of_lt_pi (by dsimp [su2Theta]; positivity) <|
    (div_lt_iff₀ (by positivity)).mpr
    (by have : ((v.val + 1 : ℕ) : ℝ) < (m + 2 : ℕ) := by exact_mod_cast Nat.succ_lt_succ v.isLt
        nlinarith [Real.pi_pos])

private noncomputable def su2K (m : ℕ) (a b c : Fin (m + 1)) : ℕ :=
  if a.val ≤ b.val + c.val ∧ b.val ≤ a.val + c.val ∧ c.val ≤ a.val + b.val ∧
      a.val + b.val + c.val ≤ 2 * m ∧ (a.val + b.val + c.val) % 2 = 0 then 1 else 0

private noncomputable def su2VTable (m : ℕ) : VTable (m + 1) := by
  open Finset Real in
  let _ := Classical.decPred (Even : ℤ → Prop)
  let sn (v : Fin (m + 1)) (n : ℕ) := sin ((n : ℝ) * su2Theta m v); let X (u v : Fin (m + 1)) : ℂ :=
    ((sin (((u.val + 1 : ℕ) : ℝ) * su2Theta m v) / sin (su2Theta m v) : ℝ) : ℂ)
  let z (v : Fin (m + 1)) : ℝ := ((m + 2 : ℕ) : ℝ) / (2 * sin (su2Theta m v) ^ 2)
  have hz (v) : 0 < z v := by have := su2SinPos m v; positivity
  have hss (a b) : sin a * sin b = (cos (a - b) - cos (a + b)) / 2 := by
    linarith [cos_sub a b, cos_add a b]
  let M : ℝ := (m + 2 : ℕ); have hMp : 0 < M := by positivity
  let cs (k : ℤ) (n : ℕ) := cos ((n + 1 : ℝ) * (k * Real.pi / M))
  have hcos (k : ℤ) (hk0 : k ≠ 0) (hklt : |k| < 2 * (m + 2 : ℤ)) :
      (∑ u : Fin (m + 1), cs k u.val) = if Even k then -1 else 0 := by
    let α := (k : ℝ) * Real.pi / (2 * M); have hs0 : sin α ≠ 0 := fun h0 => by
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h0
      have hk : n * (2 * (m + 2 : ℤ)) = k := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero
          (by have := (eq_div_iff (mul_pos two_pos hMp).ne').mp hn; dsimp [M] at this; linarith :
            (n : ℝ) * (2 * (m + 2 : ℕ)) * Real.pi = k * Real.pi)
      have hp2 : (0 : ℤ) < 2 * (m + 2) := by omega
      have := le_mul_of_one_le_left hp2.le (Int.one_le_abs fun h : n = 0 => hk0 (by simp [← hk, h]))
      conv_rhs at this => rw [← abs_of_pos hp2, ← abs_mul, hk]
      omega
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) ?_
    let f (n : ℕ) := sin ((2 * (n : ℝ) + 1) * α)
    rw [Fin.sum_univ_eq_sum_range (cs k), mul_sum, sum_congr rfl fun n _ => (by
      dsimp only [cs, f]
      rw [(by dsimp [α]; ring : (n + 1 : ℝ) * (k * Real.pi / M) = (2 * n + 2) * α),
        (by push_cast; ring : (2 * ((n + 1 : ℕ) : ℝ) + 1) * α = (2 * n + 2) * α + α),
        (by ring : (2 * (n : ℝ) + 1) * α = (2 * n + 2) * α - α), sin_add, sin_sub]; ring :
      _ = f (n + 1) - f n), sum_range_sub f]
    dsimp only [f]; rw [Nat.cast_zero, (by
      have := hMp.ne'; dsimp [α, M] at *; field_simp; push_cast; ring :
      (2 * ((m + 1 : ℕ) : ℝ) + 1) * α = k * Real.pi - α), sin_sub, sin_int_mul_pi, cos_int_mul_pi]
    rcases k.even_or_odd with h | h <;> simp [h, h.neg_one_zpow, Int.not_even_iff_odd.mpr]; ring
  have hcol (v w) : ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0 := by
    let k₁ : ℤ := v.val - w.val; let k₂ : ℤ := v.val + w.val + 2
    have hR : (∑ u : Fin (m + 1), sn v (u.val + 1) * sn w (u.val + 1)) =
        if v = w then M / 2 else 0 := by
      have ht (u : Fin (m + 1)) : sn v (u.val + 1) * sn w (u.val + 1) =
          (cs k₁ u.val - cs k₂ u.val) * 2⁻¹ := by
        have := hMp.ne'; dsimp [sn, cs, su2Theta, M, k₁, k₂] at *
        rw [hss, div_eq_mul_inv]; congr 2 <;> (congr 1; field_simp; push_cast; ring)
      rw [sum_congr rfl fun u _ => ht u, ← sum_mul, sum_sub_distrib,
        hcos k₂ (by omega) (by rw [abs_of_pos (by omega)]; omega)]
      rcases eq_or_ne v w with rfl | hvw
      · rw [if_pos rfl, if_pos ⟨v.val + 1, by dsimp [k₂]; ring⟩]; simp [cs, k₁, M]; ring
      · have hp : Even k₁ ↔ Even k₂ := by simp only [k₁, k₂, Int.even_iff]; omega
        rw [if_neg hvw, hcos k₁ (fun h => hvw (Fin.ext (by omega))) (by rw [abs_lt]; omega)]
        by_cases h1 : Even k₁ <;> simp [h1, hp.mp, mt hp.mpr]
    have hp : (∑ u, X u v * star (X u w)) =
        (((∑ u : Fin (m + 1), sn v (u.val + 1) * sn w (u.val + 1)) /
          (sin (su2Theta m v) * sin (su2Theta m w)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sum, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun _ _ => by
        simp only [X, sn, Complex.ofReal_div, Complex.ofReal_mul, Complex.star_def, map_div₀,
          Complex.conj_ofReal, div_mul_div_comm]; rw [div_eq_mul_inv]
    rw [hp, hR]
    rcases eq_or_ne v w with rfl | h; · simp only [↓reduceIte, z, M, sq, div_div]
    · simp [h]
  have hmul (a b v) : ∑ c, (su2K m a b c : ℂ) * X c v = X a v * X b v := by
    let θ := su2Theta m v; have hsv := (su2SinPos m v).ne'
    let L := max a.val b.val - min a.val b.val
    let U := min (a.val + b.val) (2 * m - (a.val + b.val)); let N := (U - L) / 2
    have hbij : (∑ c, (su2K m a b c : ℝ) * sn v (c.val + 1)) =
        ∑ k ∈ range (N + 1), sn v (L + 2 * k + 1) := Eq.symm <| sum_bij_ne_zero
      (fun k hk _ => (⟨L + 2 * k, by have := mem_range.mp hk; omega⟩ : Fin (m + 1)))
      (fun _ _ _ => mem_univ _)
      (fun i _ _ j _ _ h => by have : L + 2 * i = L + 2 * j := congrArg Fin.val h; omega)
      (fun c _ hne => by
        dsimp only [su2K] at hne; split_ifs at hne with hc
        · have he : L + 2 * ((c.val - L) / 2) = c.val := by omega
          exact ⟨(c.val - L) / 2, mem_range.mpr (by omega),
            fun h0 => hne (by rw [he] at h0; simp [h0]), Fin.ext he⟩
        · simp at hne)
      fun k hk _ => by
        have := mem_range.mp hk
        have h1 : su2K m a b ⟨L + 2 * k, by omega⟩ = 1 := if_pos (by dsimp [su2K]; omega)
        rw [h1, Nat.cast_one, one_mul]
    let g (k : ℕ) := -cos ((L + 2 * (k : ℝ)) * θ) / 2
    have hR : sin θ * ∑ c, (su2K m a b c : ℝ) * sn v (c.val + 1) =
        sn v (a.val + 1) * sn v (b.val + 1) := by
      rw [hbij, mul_sum, sum_congr rfl fun k _ => (by
        dsimp only [sn, g, θ]; rw [mul_comm, hss]; push_cast
        rw [(by ring : (L + 2 * (k : ℝ) + 1) * θ - θ = (L + 2 * k) * θ),
          (by ring : (L + 2 * (k : ℝ) + 1) * θ + θ = (L + 2 * (k + 1)) * θ)]; ring :
        _ = g (k + 1) - g k), sum_range_sub g]
      have hL : cos ((L : ℝ) * θ) =
        cos (((a.val + 1 : ℕ) : ℝ) * θ - ((b.val + 1 : ℕ) : ℝ) * θ) := by
        rcases le_total b.val a.val with h | h <;>
          [rw [(by omega : L = a.val - b.val)]; rw [(by omega : L = b.val - a.val), ← cos_neg]] <;>
          (rw [Nat.cast_sub h]; congr 1; push_cast; ring)
      have hU : cos ((U + 2 : ℝ) * θ) =
          cos (((a.val + 1 : ℕ) : ℝ) * θ + ((b.val + 1 : ℕ) : ℝ) * θ) := by
        dsimp only [U]; rcases le_total (a.val + b.val) (2 * m - (a.val + b.val)) with h | h
        · rw [min_eq_left h]; congr 1; push_cast; ring
        · rw [min_eq_right h, Nat.cast_sub (by omega), (by
            have := hMp.ne'; dsimp [θ, su2Theta, M] at *; field_simp; push_cast; ring :
            (((2 * m : ℕ) : ℝ) - ((a.val + b.val : ℕ) : ℝ) + 2) * θ =
              -(((a.val + 1 : ℕ) : ℝ) * θ + ((b.val + 1 : ℕ) : ℝ) * θ) +
                ((v.val + 1 : ℕ) : ℝ) * (2 * Real.pi)), cos_add_nat_mul_two_pi, cos_neg]
      have hN : (L : ℝ) + 2 * ((N + 1 : ℕ) : ℝ) = U + 2 :=
        by exact_mod_cast (by omega : L + 2 * (N + 1) = U + 2)
      dsimp only [g, sn, θ]; rw [Nat.cast_zero, mul_zero, add_zero, hN, hL, hU, hss]; ring
    simpa only [X, θ, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast] using congrArg Complex.ofReal (by
        have hsd : (∑ c, (su2K m a b c : ℝ) * (sn v (c.val + 1) / sin θ)) =
          (∑ c, (su2K m a b c : ℝ) * sn v (c.val + 1)) / sin θ := by
          simp_rw [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
        rw [hsd, div_mul_div_comm,
          div_eq_div_iff hsv (mul_ne_zero hsv hsv), ← hR]; ring :
        (∑ c, (su2K m a b c : ℝ) * (sn v (c.val + 1) / sin θ)) =
          (sn v (a.val + 1) / sin θ) * (sn v (b.val + 1) / sin θ))
  exact { X, z, K := su2K m, one := 0, dual := id, z_pos := hz
          one_row := fun v => by
            simp only [X, Fin.val_zero, zero_add, Nat.cast_one, one_mul,
              div_self (su2SinPos m v).ne', Complex.ofReal_one]
          dual_row := fun _ _ => by simp only [X, id_eq, Complex.star_def, Complex.conj_ofReal]
          col_orth := hcol, verlinde := vTableOfMul hz hcol hmul }

private noncomputable def blob4RealVTable : VTable 5 := by
  open Matrix in
  let s := Real.sqrt 2; have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Xr : Fin 5 → Fin 5 → ℝ := ![![1, 1, 1, 1, 1], ![4, 0, -1, 1 + s, 1 - s],
    ![6, 0, 1, -1, -1], ![4, 0, -1, -s, s], ![1, -1, 1, 1, 1]]
  let X (u v : Fin 5) : ℂ := (Xr u v : ℂ); let z : Fin 5 → ℝ := ![70, 2, 5, 8 + 2 * s, 8 - 2 * s]
  have hz (v) : 0 < z v := by
    have : 0 ≤ s ∧ s < 2 := ⟨Real.sqrt_nonneg 2, by nlinarith [hs2]⟩
    fin_cases v <;> (dsimp [z]; linarith)
  have hcol (v w) : ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0 := by
    simpa [X, apply_ite Complex.ofReal] using congrArg Complex.ofReal (by
      rw [Fin.sum_univ_five]; fin_cases v <;> fin_cases w <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Xr, z, cons_val_zero,
          cons_val_one, cons_val, ↓reduceIte, Fin.reduceEq]
         first | (ring; done) | linear_combination 2 * hs2 | linear_combination -2 * hs2) :
      ∑ u, Xr u v * Xr u w = if v = w then z v else 0)
  have hma (a b v) (hab : a ≤ b) : ∑ c, (blob4Mul 0 a b c : ℂ) * X c v = X a v * X b v := by
    simpa [X] using congrArg Complex.ofReal (by
      rw [Fin.sum_univ_five]; fin_cases a <;> fin_cases b <;>
        first | exact absurd (Fin.le_def.mp hab) (by omega) | fin_cases v <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, blob4Mul, Xr,
          cons_val_zero, cons_val_one, cons_val, ↓reduceIte, Fin.reduceEq, and_self, and_false,
          false_and, or_true, true_or, or_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
         first | (ring; done) | linear_combination hs2 | linear_combination -hs2) :
      ∑ c, (blob4Mul 0 a b c : ℝ) * Xr c v = Xr a v * Xr b v)
  have hmul (a b v) : ∑ c, (blob4Mul 0 a b c : ℂ) * X c v = X a v * X b v :=
    (le_total a b).elim (hma a b v) fun h => by
      simpa only [blob4Mul_comm 0 a b, mul_comm (X a v)] using hma b a v h
  exact { X, z, K := blob4Mul 0, one := 0, dual := id, z_pos := hz
          one_row := fun v => by fin_cases v <;> simp [X, Xr], dual_row := fun _ _ => by simp [X]
          col_orth := hcol, verlinde := vTableOfMul hz hcol hmul }

private noncomputable def blob4IntCodegVTable : VTable 5 := by
  open Matrix Complex in
  let s := Real.sqrt 7
  have hIs : (I * (s : ℂ)) ^ 2 = -7 := by
    rw [mul_pow, I_sq, (by exact_mod_cast Real.sq_sqrt (by norm_num) : (s : ℂ) ^ 2 = 7)]; ring
  let α : ℂ := (1 + I * s) / 2; let β : ℂ := (1 - I * s) / 2
  have hsα : star α = β := by simp [α, β, sub_eq_add_neg]
  have hsβ : star β = α := by rw [← hsα, star_star]
  have hβ : β = 1 - α := by dsimp [α, β]; ring
  have hα2 : α ^ 2 = α - 2 := by dsimp [α]; linear_combination hIs / 4
  let X : Fin 5 → Fin 5 → ℂ := ![![1, 1, 1, 1, 1], ![4, 0, -1, α, β],
    ![6, 0, 1, -1, -1], ![4, 0, -1, β, α], ![1, -1, 1, 1, 1]]
  let z : Fin 5 → ℝ := ![70, 2, 5, 7, 7]; have hz (v) : 0 < z v := by fin_cases v <;> norm_num [z]
  have hcol (v w) : ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0 := by
    rw [Fin.sum_univ_five]; fin_cases v <;> fin_cases w <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, X, z, cons_val_zero,
        cons_val_one, cons_val, hsα, hsβ, star_one, star_zero, star_neg, star_ofNat,
        ↓reduceIte, Fin.reduceEq, ofReal_ofNat]
       first | (ring; done) | (simp only [hβ]; first
         | (ring; done) | linear_combination -2 * hα2 | linear_combination 2 * hα2))
  have hma (a b v) (hab : a ≤ b) : ∑ c, (blob4Mul 2 a b c : ℂ) * X c v = X a v * X b v := by
    rw [Fin.sum_univ_five]; fin_cases a <;> fin_cases b <;>
      first | exact absurd (Fin.le_def.mp hab) (by omega) | fin_cases v <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, blob4Mul, X,
        cons_val_zero, cons_val_one, cons_val, hβ, ↓reduceIte, Fin.reduceEq, and_self, and_false,
        false_and, or_true, true_or, or_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
       first | (ring; done) | linear_combination hα2 | linear_combination -hα2)
  have hmul (a b v) : ∑ c, (blob4Mul 2 a b c : ℂ) * X c v = X a v * X b v :=
    (le_total a b).elim (hma a b v) fun h => by
      simpa only [blob4Mul_comm 2 a b, mul_comm (X a v)] using hma b a v h
  exact { X, z, K := blob4Mul 2, one := 0, dual := blob4Dual 2, z_pos := hz
          one_row := fun v => by fin_cases v <;> simp [X]
          dual_row := fun u v => by fin_cases u <;> fin_cases v <;> simp [X, blob4Dual, hsα, hsβ]
          col_orth := hcol, verlinde := vTableOfMul hz hcol hmul }

private noncomputable def s3VTable : VTable 3 := by
  let X : Fin 3 → Fin 3 → ℂ := ![![1, 1, 1], ![2, 0, -1], ![1, -1, 1]]
  let z : Fin 3 → ℝ := ![6, 2, 3]
  let K : Fin 3 → Fin 3 → Fin 3 → ℕ := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 1, 1], ![0, 1, 0]], ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]]
  have hz (v) : 0 < z v := by fin_cases v <;> norm_num [z]
  have hc (v w) : ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0 := by
    rw [Fin.sum_univ_three]; fin_cases v <;> fin_cases w <;>
      (simp only [Fin.isValue, X, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, star_one, star_zero, star_neg, star_ofNat,
        ↓reduceIte, Fin.reduceEq]; norm_num)
  exact { X, z, K, one := 0, dual := id, z_pos := hz
          one_row := fun v => by fin_cases v <;> simp [X]
          dual_row := fun u v => by fin_cases u <;> fin_cases v <;> simp [X], col_orth := hc
          verlinde := vTableOfMul hz hc fun a b v => by
            rw [Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> fin_cases v <;>
              (simp only [Fin.isValue, K, X, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; norm_num) }

private def whXor : ∀ a : ℕ, Fin (2 ^ a) → Fin (2 ^ a) → Fin (2 ^ a)
  | 0, _, _ => 0
  | a + 1, u, v =>
      let lo := whXor a ⟨u.val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩
        ⟨v.val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩
      ⟨((u.val / 2 ^ a + v.val / 2 ^ a) % 2) * 2 ^ a + lo.val, by
        linarith [Nat.mul_le_mul_right (2 ^ a) (by omega : (u.val / 2 ^ a + v.val / 2 ^ a) % 2 ≤ 1),
          lo.isLt, pow_succ' 2 a]⟩

private def whSign : ∀ a : ℕ, Fin (2 ^ a) → Fin (2 ^ a) → ℤ
  | 0, _, _ => 1
  | a + 1, u, v => (if u.val / 2 ^ a = 1 ∧ v.val / 2 ^ a = 1 then -1 else 1) *
      whSign a ⟨u.val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩
        ⟨v.val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩

private noncomputable def whVTable (a : ℕ) :
    {T : VTable (2 ^ a) // T.dual = id ∧
      ∀ u u', ∑ v, T.X u v * star (T.X u' v) = if u = u' then ((2 ^ a : ℕ) : ℂ) else 0} := by
  have hb {n} (u : Fin (2 ^ (n + 1))) : u.val / 2 ^ n = 0 ∨ u.val / 2 ^ n = 1 :=
    (Nat.lt_succ_iff_lt_or_eq.mp (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact u.isLt))).imp_left
      Nat.lt_one_iff.mp
  have hdm {n h} (l : Fin (2 ^ n)) :
      (h * 2 ^ n + l.val) / 2 ^ n = h ∧ (h * 2 ^ n + l.val) % 2 ^ n = l.val :=
    ⟨by rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_zero_iff.mpr (Or.inr l.isLt),
      add_zero], by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]⟩
  have hsym (n) : ∀ u v, whSign n u v = whSign n v u := by
    induction n with | zero => intros; rfl | succ _ ih => intros; simp [whSign, and_comm, ih]
  have h0 (n) : ∀ v, whSign n 0 v = 1 := by
    induction n with | zero => intros; rfl | succ _ ih => intros; simp [whSign, ih]
  let lo {n} (u : Fin (2 ^ (n + 1))) : Fin (2 ^ n) := ⟨u.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
  have hmul (n) : ∀ u u' v, whSign n u v * whSign n u' v = whSign n (whXor n u u') v := by
    induction n with | zero => intros; simp [whSign] | succ n ih =>
      intro u u' v; obtain ⟨hd, hm⟩ := hdm (h := (u.val / 2 ^ n + u'.val / 2 ^ n) % 2)
        (whXor n (lo u) (lo u'))
      simp only [whSign, whXor, lo, hd, hm, Fin.eta, ← ih]
      rcases hb u with p | p <;> rcases hb u' with q | q <;> rcases hb v with r | r <;>
        (rw [p, q, r]; norm_num)
  have hco (n) : ∀ v w, ∑ u, whSign n u v * whSign n u w = if v = w then (2 ^ n : ℤ) else 0 := by
    induction n with
    | zero => intro v w; simp [Fin.eq_zero v, Fin.eq_zero w, whSign]
    | succ n ih =>
      intro v w; let e := finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)
      let sg (b x : ℕ) : ℤ := if b = 1 ∧ x = 1 then -1 else 1
      have ht (b r) : whSign (n + 1) (e (b, r)) v * whSign (n + 1) (e (b, r)) w =
          (sg b.val (v.val / 2 ^ n) * sg b.val (w.val / 2 ^ n)) *
            (whSign n r (lo v) * whSign n r (lo w)) := by
        obtain ⟨hd, hm⟩ := hdm (h := b.val) r
        have he : (e (b, r)).val = b.val * 2 ^ n + r.val := by
          change r.val + 2 ^ n * b.val = _; ring
        simp only [whSign, sg, lo, he, hd, hm, Fin.eta]; ring
      have heq : v = w ↔ v.val / 2 ^ n = w.val / 2 ^ n ∧ lo v = lo w :=
        ⟨fun h => by simp [h], fun ⟨p, q⟩ => Fin.ext <| by
          have hl : v.val % 2 ^ n = w.val % 2 ^ n := congrArg Fin.val q
          rw [← Nat.div_add_mod v.val (2 ^ n), ← Nat.div_add_mod w.val (2 ^ n), p, hl]⟩
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [ht, ← Finset.mul_sum, ih, ← Finset.sum_mul, Fin.sum_univ_two, heq]
      rcases hb v with p | p <;> rcases hb w with q | q <;> by_cases hl : lo v = lo w <;>
        simp [sg, p, q, hl, pow_succ', two_mul]
  let X (u v : Fin (2 ^ a)) : ℂ := (whSign a u v : ℂ); let z (_ : Fin (2 ^ a)) : ℝ := (2 ^ a : ℕ)
  let K (u u' c : Fin (2 ^ a)) : ℕ := if c = whXor a u u' then 1 else 0
  have hz (v) : 0 < z v := by positivity
  have hcol (v w) : ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0 := by
    simpa [X, z, apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ))
      (hco a v w)
  exact ⟨{ X, z, K, one := 0, dual := id, z_pos := hz, one_row := fun _ => by simp [X, h0]
           dual_row := fun _ _ => by simp [X], col_orth := hcol
           verlinde := vTableOfMul hz hcol fun u u' v => by
             simpa [K, X] using congrArg (Int.cast (R := ℂ)) (hmul a u u' v).symm },
    rfl, fun u u' => by simp_rw [X, hsym a u, hsym a u']; exact hcol u u'⟩

private theorem verlinde_unweighted_row_iff (r : ℕ) (hr : 1 ≤ r) :
    (∃ T : VTable r, T.dual = id ∧
      ∀ u u', ∑ v, T.X u v * star (T.X u' v) = if u = u' then (r : ℂ) else 0) ↔
    ∃ a : ℕ, r = 2 ^ a := by
  open Finset Complex in
  refine ⟨fun ⟨T, hsd, hunw⟩ => ?_, fun ⟨a, ha⟩ => ha ▸ ⟨(whVTable a).1, (whVTable a).2⟩⟩
  have hrp : (0 : ℝ) < r := by positivity
  let Xr u v := (T.X u v).re; have hXre (u v) : T.X u v = (Xr u v : ℂ) :=
    (conj_eq_iff_re.mp (hsd ▸ T.dual_row u v).symm).symm
  have hXro (u u') : ∑ v, Xr u v * Xr u' v = if u = u' then (r : ℝ) else 0 := ofReal_injective <| by
      have h := hunw u u'; simp_rw [hXre] at h; simpa [apply_ite ofReal] using h
  have hXrc (v) : ∑ u, Xr u v ^ 2 = r := ofReal_injective <| by
    have hz := rowOrthOfCol (X := fun u w => T.X w u) (fun _ => hrp) hunw v v
    rw [if_pos rfl] at hz; simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv,
      div_eq_one_iff_eq (ofReal_ne_zero.mpr hrp.ne'), hXre] at hz
    rw [ofReal_sum]; simpa [sq] using hz
  obtain ⟨F, hFK, hF1, hFd, hFc, _⟩ := vTableFRing T
  have hXrm (a b v) : ∑ c, (F.mul a b c : ℝ) * Xr c v = Xr a v * Xr b v := by
    have h := congrArg re (hFK ▸ vTableCharMul T a b v)
    conv_rhs at h => rw [hXre a v, hXre b v]
    simpa [Xr] using h
  have hXr1 (v) : Xr F.one v = 1 := by simp [Xr, hF1, T.one_row]
  have hdl (b) : F.mul b b F.one = 1 := by simpa [hFd, hsd] using F.dual_left b b
  let S v := ∑ u, Xr u v; let B b c := ∑ u, F.mul u b c; let A b c := ∑ s, B b s * B s c
  have hBs (b c) : B b c = B c b := sum_congr rfl fun _ _ => Nat.cast_inj (R := ℂ).mp <| by
    simp only [hFK, T.verlinde, ← T.dual_row, hsd, id_eq]; exact sum_congr rfl fun _ _ => by ring
  have hAs (c d) : A c d = A d c := sum_congr rfl fun s _ => by rw [hBs c s, hBs s d, mul_comm]
  have hBe (b v) : ∑ c, (B b c : ℝ) * Xr c v = S v * Xr b v := by
    simp_rw [B, Nat.cast_sum, sum_mul]; rw [sum_comm]; simp_rw [hXrm, ← sum_mul]; rfl
  have hAe (b v) : ∑ c, (A b c : ℝ) * Xr c v = S v ^ 2 * Xr b v := by
    simp_rw [A, Nat.cast_sum, Nat.cast_mul, sum_mul]; rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, hBe, mul_left_comm _ (S v), ← mul_sum, hBe, sq, mul_assoc]
  have hAp (c) : 1 ≤ A F.one c := (Nat.mul_le_mul
    ((hdl F.one).symm.le.trans (single_le_sum (f := (F.mul · F.one F.one)) (by simp) (mem_univ _)))
    ((by simp [F.mul_one] : 1 ≤ F.mul c F.one c).trans
      (single_le_sum (f := (F.mul · F.one c)) (by simp) (mem_univ c)))).trans
    (single_le_sum (f := fun s => B F.one s * B s c) (by simp) (mem_univ F.one))
  obtain ⟨v₀, _, hmax⟩ := univ.exists_max_image (fun v => S v ^ 2) ⟨F.one, mem_univ _⟩
  have hSp : 0 < S v₀ ^ 2 := by
    have hs : ∑ v, S v = r := by
      dsimp [S]; rw [sum_comm];
        simp [fun u => (by simpa [hXr1] using hXro u F.one : ∑ v, Xr u v = _)]
    obtain ⟨v₁, _, hv⟩ := exists_ne_zero_of_sum_ne_zero (hs.symm ▸ hrp.ne')
    exact (sq_pos_of_ne_zero hv).trans_le (hmax v₁ (mem_univ _))
  let y b := |Xr b v₀|
  have htr (b) : 0 ≤ (∑ c, (A b c : ℝ) * y c) - S v₀ ^ 2 * y b := sub_nonneg.mpr <|
    (by rw [hAe, abs_mul, abs_of_pos hSp] : _ = |∑ c, (A b c : ℝ) * Xr c v₀|).trans_le
      ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]))
  have hpl (f g : Fin r → ℝ) :
      ∑ v, (∑ b, f b * Xr b v) * (∑ c, g c * Xr c v) = r * ∑ b, f b * g b := by
    simp_rw [sum_mul, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; simp_rw [mul_mul_mul_comm (f b) _ (g _), ← mul_sum, hXro]; simp; ring
  have hs0 {f : Fin r → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ 0) (i) : f i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ => hf j).mp (le_antisymm hs (sum_nonneg fun j _ => hf j))
      i (mem_univ i)
  have hnn (c) : 0 ≤ Xr c v₀ := by
    have hqd : (r : ℝ) * ∑ b, y b * ∑ c, (A b c : ℝ) * y c ≤ r * (S v₀ ^ 2 * ∑ b, y b ^ 2) := by
      simp_rw [sq (y _)]; rw [← hpl, mul_left_comm, ← hpl, mul_sum]; refine sum_le_sum fun v _ => ?_
      have hAy : (∑ c, (∑ d, (A c d : ℝ) * y d) * Xr c v) = S v ^ 2 * ∑ b, y b * Xr b v := by
        simp_rw [sum_mul]; rw [sum_comm]; trans ∑ d, y d * ∑ c, (A d c : ℝ) * Xr c v
        · refine sum_congr rfl fun d _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun c _ => by rw [hAs c d]; ring
        · simp_rw [hAe, mul_left_comm (y _), ← mul_sum]
      rw [hAy, ← mul_assoc, mul_comm _ (S v ^ 2), mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hmax v (mem_univ _)) (sq_nonneg _)
    have h0 := hs0 (fun b => mul_nonneg (abs_nonneg _) (htr b)) (by
      have : (∑ b, y b * ((∑ c, (A b c : ℝ) * y c) - S v₀ ^ 2 * y b)) =
          (∑ b, y b * ∑ c, (A b c : ℝ) * y c) - S v₀ ^ 2 * ∑ b, y b ^ 2 := by
        simp_rw [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm (y _), ← sq]
      nlinarith) F.one
    simp only [y, hXr1, abs_one, one_mul, mul_one] at h0
    have hc := hs0 (fun d => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (le_abs_self _)))
      (by simp_rw [mul_sub, sum_sub_distrib, hAe]; rw [hXr1]; linarith :
        ∑ d, (A F.one d : ℝ) * (y d - Xr d v₀) ≤ 0) c
    exact abs_eq_self.mp (sub_eq_zero.mp
      ((mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr (by have := hAp c; omega))))
  have he1 (u) : Xr u v₀ = 1 := by
    have h0 := hs0 (f := fun w => Xr w v₀ ^ 2 - 1) (fun w => sub_nonneg.mpr <| by
      rw [sq, ← hXrm w w v₀, ← add_sum_erase _ _ (mem_univ F.one), hdl, Nat.cast_one, one_mul, hXr1]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hnn _)))
      (by simp [sum_sub_distrib, hXrc v₀]) u
    exact (sq_eq_one_iff.mp (by linarith)).resolve_right (by have := hnn u; linarith)
  have hdp : FRingDimPres (fun _ => 1) F := ⟨rfl, fun _ => rfl, fun a b => by
    simpa using (by exact_mod_cast (by simpa [he1] using hXrm a b v₀ : (∑ c,
      (F.mul a b c : ℝ)) = 1) :
      ∑ c, F.mul a b c = 1)⟩
  choose op hop using fun a b => (fRing_one_dim_perm hdp (fun _ => Nat.one_pos) (e := b) rfl a).1
  have hoe {a b c} (h : F.mul a b c = 1) : c = op a b := by
    rw [(hop a b).2 c] at h; split_ifs at h with hc; exact hc
  have hcm (a b) : op a b = op b a := hoe ((hFc b a _).trans (((hop a b).2 _).trans (if_pos rfl)))
  have hz0 (a) : op F.one a = a := (hoe ((F.one_mul a a).trans (if_pos rfl))).symm
  have hsl (a) : op a a = F.one := (hoe (hdl a)).symm
  let np : ℕ → Fin r → Fin r := @npowRec _ ⟨F.one⟩ ⟨op⟩
  let zp : ℤ → Fin r → Fin r := @zpowRec _ ⟨F.one⟩ ⟨op⟩ ⟨id⟩ np
  let _ : CommGroup (Fin r) :=
    { mul := op, one := F.one, inv := id, div := op, div_eq_mul_inv := fun _ _ => rfl,
      npow := np, npow_zero := fun _ => rfl, npow_succ := fun _ _ => rfl,
      zpow := zp, zpow_zero' := fun _ => rfl, zpow_succ' := fun _ _ => rfl,
      zpow_neg' := fun _ _ => rfl,
      one_mul := hz0, mul_comm := hcm
      mul_one := fun a => (hcm a _).trans (hz0 a), inv_mul_cancel := hsl
      mul_assoc := fun a b c => by
        have h := F.mul_assoc a b c (op (op a b) c)
        rw [sum_eq_single (op a b) (fun _ _ hn => by simp [(hop a b).2, hn]) (by simp),
          sum_eq_single (op b c) (fun _ _ hn => by simp [(hop b c).2, hn]) (by simp)] at h
        simp only [fun x y => (hop x y).2, ↓reduceIte, mul_one] at h
        split_ifs at h with he; exact he }
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [Nat.card_eq_fintype_card] using (IsPGroup.iff_card (p := 2) (G := Fin r)).mp
    fun x => ⟨1, by rw [pow_one, sq]; exact hsl x⟩

private theorem hopfTransportInv {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [Ring A] [Ring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) (hinv : ∀ b : B, HopfAlgebra.antipode k (HopfAlgebra.antipode k b) = b) :
    ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct
        (@HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x) = x) ∧
      (∀ z : B, TensorProduct.comm k B B (Coalgebra.comul (R := k) z) ≠
          Coalgebra.comul (R := k) z →
        @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
          (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) ≠
          @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) := by
  obtain ⟨H, hA, hS, hC⟩ := hopfTransportCore e
  exact ⟨H, hA, fun x => by rw [hS, hS, e.apply_symm_apply, hinv, e.symm_apply_apply],
    fun z hz h => hz (hC z h)⟩

private def mmCharOfOne {k : Type u} [CommRing k] {r : ℕ} {d : Fin r → ℕ} {i : Fin r}
    (hi : d i = 1) : MultiMat k d →ₐ[k] k where
  toFun f := f i ⟨0, by omega⟩ ⟨0, by omega⟩
  map_one' := rfl
  map_mul' f g := by
    let z : Fin (d i) := ⟨0, by omega⟩
    change ∑ s : Fin (d i), f i z s * g i s z = f i z z * g i z z
    exact Finset.sum_eq_single z (fun s _ h => absurd (Fin.ext (by have := s.isLt; omega)) h)
      (by simp)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]

private lemma mm_nontrivial_of_pos {k : Type u} [CommRing k] [Nontrivial k]
    {r : ℕ} {d : Fin r → ℕ} {i : Fin r} (hi : 0 < d i) : Nontrivial (MultiMat k d) :=
  ⟨0, 1, fun h => zero_ne_one (congrFun (congrFun (congrFun h i) ⟨0, hi⟩) ⟨0, hi⟩)⟩

private theorem hopfTransportFull {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [Ring A] [Ring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) (hinv : ∀ b : B, HopfAlgebra.antipode k (HopfAlgebra.antipode k b) = b)
    (hnc : ∃ z : B, TensorProduct.comm k B B (Coalgebra.comul (R := k) z) ≠
      Coalgebra.comul (R := k) z) :
    ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct
        (@HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x) = x) ∧
      ∃ x : A, @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
        (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ≠
        @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x := by
  obtain ⟨H, hA, hi, hn⟩ := hopfTransportInv e hinv; obtain ⟨z, hz⟩ := hnc
  exact ⟨H, hA, hi, e.symm z, hn z hz⟩

private lemma symBicross_finrank (k : Type u) [Field k] (m : ℕ) :
    Module.finrank k (SymBicross k m) = (m + 2).factorial := by
  have h := LinearEquiv.finrank_eq
    ({ toFun := fun f : SymBicross k m => f.val, invFun := fun g => ⟨g⟩,
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
       left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
      SymBicross k m ≃ₗ[k] (ZMod (m + 2) × Equiv.Perm (Fin (m + 1)) → k))
  have _ : NeZero (m + 2) := ⟨by omega⟩
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, ZMod.card,
    Fintype.card_perm, Fintype.card_fin, ← Nat.factorial_succ]

private lemma whaSimpleUnit_of_set {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (X : WHA k A) (et : A →ₗ[k] A) (he : ∀ y : A, whaEpsT X y = et y)
    (h2 : ∀ S : Set A, (0 : A) ∈ S → (∀ x y : A, x ∈ S → y ∈ S → x + y ∈ S) →
      (∀ (c : k) (x : A), x ∈ S → c • x ∈ S) → (∀ x : A, x ∈ S → ∃ y : A, et y = x) →
      (∀ a x : A, x ∈ S → et (a * x) ∈ S) → (∀ x : A, x ∈ S → x = 0) ∨ ∀ y : A, et y ∈ S)
    (S : AddSubgroup (LinearMap.range (whaEpsT X)))
    (hmul : ∀ (a : A) (z : LinearMap.range (whaEpsT X)),
      z ∈ S → ⟨whaEpsT X (a * z.1), ⟨_, rfl⟩⟩ ∈ S)
    (hsm : ∀ (c : k) (z : LinearMap.range (whaEpsT X)), z ∈ S → c • z ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  let E := whaEpsT X
  rcases h2 {x | ∃ hx : x ∈ LinearMap.range E, ⟨x, hx⟩ ∈ S}
      ⟨⟨0, map_zero E⟩, S.zero_mem⟩
      (fun _ _ ⟨h1, m1⟩ ⟨h2, m2⟩ => ⟨Submodule.add_mem _ h1 h2, S.add_mem m1 m2⟩)
      (fun c _ ⟨h1, m1⟩ => ⟨Submodule.smul_mem _ c h1, hsm c ⟨_, h1⟩ m1⟩)
      (fun _ ⟨⟨y, hy⟩, _⟩ => ⟨y, (he y).symm.trans hy⟩)
      (fun a z ⟨hx, mx⟩ =>
        have hz : et (a * z) ∈ LinearMap.range E := ⟨a * z, he (a * z)⟩
        have hsub : (⟨et (a * z), hz⟩ : LinearMap.range E) = ⟨E (a * z), ⟨_, rfl⟩⟩ :=
          Subtype.ext (he (a * z)).symm
        ⟨hz, hsub ▸ hmul a ⟨z, hx⟩ mx⟩) with hb | ht
  · exact Or.inl ((AddSubgroup.eq_bot_iff_forall S).mpr fun ⟨z, hz⟩ m => Subtype.ext (hb z ⟨hz, m⟩))
  · refine Or.inr ((AddSubgroup.eq_top_iff' S).mpr fun ⟨z, ⟨y, hy⟩⟩ => ?_)
    obtain ⟨hz, m⟩ := ht y
    have hsub : (⟨z, ⟨y, hy⟩⟩ : LinearMap.range E) = ⟨et y, hz⟩ :=
      Subtype.ext (hy.symm.trans (he y))
    exact hsub ▸ m

private lemma whaSimpleUnit_to_set {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (X : WHA k A) (et : A →ₗ[k] A) (he : ∀ y : A, whaEpsT X y = et y) (h : whaSimpleUnit X) :
    (∃ x : A, et x ≠ 0) ∧ ∀ S : Set A, (0 : A) ∈ S → (∀ x y : A, x ∈ S → y ∈ S → x + y ∈ S) →
      (∀ (c : k) (x : A), x ∈ S → c • x ∈ S) → (∀ x : A, x ∈ S → ∃ y : A, et y = x) →
      (∀ a x : A, x ∈ S → et (a * x) ∈ S) → (∀ x : A, x ∈ S → x = 0) ∨ ∀ y : A, et y ∈ S := by
  refine ⟨by
    obtain ⟨⟨u, x, rfl⟩, ⟨v, y, rfl⟩, hne⟩ := h.1
    by_cases hx : et x = 0
    · exact ⟨y, fun hy => hne (Subtype.ext ((he x).trans (hx.trans (hy.symm.trans (he y).symm))))⟩
    · exact ⟨x, hx⟩, fun S h0 hadd hsm hrng hmul => ?_⟩
  let G : AddSubgroup (LinearMap.range (whaEpsT X)) :=
    { carrier := {z | z.1 ∈ S}, zero_mem' := h0, add_mem' := hadd _ _,
      neg_mem' := fun {z} hz => by simpa using hsm (-1) z.1 hz }
  rcases h.2 G (fun a z hz => by change whaEpsT X (a * z.1) ∈ S; rw [he]; exact hmul a z.1 hz)
    (fun c z hz => hsm c z.1 hz)
    with hb | ht
  · refine Or.inl fun x hx => ?_
    obtain ⟨y, rfl⟩ := hrng x hx
    have hm : (⟨whaEpsT X y, y, rfl⟩ : LinearMap.range (whaEpsT X)) ∈ G := by
      change whaEpsT X y ∈ S; rw [he]; exact hx
    exact (he y).symm.trans (congrArg Subtype.val ((AddSubgroup.eq_bot_iff_forall G).mp hb _ hm))
  · refine Or.inr fun y => ?_
    have hy : whaEpsT X y ∈ S := (AddSubgroup.eq_top_iff' G).mp ht ⟨whaEpsT X y, y, rfl⟩
    rwa [he] at hy

end Helpers

@[expose] public section

universe u v w

open scoped TensorProduct

namespace Mathoverflow424869

/-- A `k`-algebra `A` admits a Hopf algebra structure over `k` extending its given ring and
`k`-algebra structures. -/
def AdmitsHopfAlgebra (k : Type u) (A : Type v) [CommSemiring k] [Semiring A] [Algebra k A] :
    Prop :=
  ∃ H : HopfAlgebra k A, H.toAlgebra = ‹Algebra k A›

/-- Finite direct product `∏ᵢ M_{dᵢ}(k)` of matrix algebras over `k`. -/
abbrev MultiMatrix (k : Type u) {r : ℕ} (d : Fin r → ℕ) : Type u :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k

/-- A finite-rank unital transitive rigid based ring (fusion ring) of rank `r` with nonnegative
integer structure constants `N_{i,j}^l`, unit index `one`, and involutive duality `dual`. -/
structure FusionRing (r : ℕ) where
  mul : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  mul_assoc : ∀ i j l m : Fin r,
    ∑ s : Fin r, mul i j s * mul s l m = ∑ s : Fin r, mul i s m * mul j l s
  one_mul : ∀ j m : Fin r, mul one j m = if m = j then 1 else 0
  mul_one : ∀ i m : Fin r, mul i one m = if m = i then 1 else 0
  dual_invol : ∀ i : Fin r, dual (dual i) = i
  dual_left : ∀ i j : Fin r, mul (dual i) j one = if i = j then 1 else 0
  dual_right : ∀ i j : Fin r, mul i (dual j) one = if i = j then 1 else 0

/-- A fusion ring `F` is dimension-preserving for `d : Fin r → ℕ` if `d_{one} = 1`,
`d_{dual(i)} = d_i`, and `∑_l N_{i,j}^l d_l = d_i d_j` for all `i, j`. -/
def FusionRing.IsDimPreserving {r : ℕ} (F : FusionRing r) (d : Fin r → ℕ) : Prop :=
  d F.one = 1 ∧ (∀ i : Fin r, d (F.dual i) = d i) ∧
    ∀ i j : Fin r, ∑ l : Fin r, F.mul i j l * d l = d i * d j

/-- Wedderburn block sizes `[1, 1, 2, 3, 3, 4, 4, 8]` of Okada's fifth algebra (`dim = 120`). -/
def okadaFifthDim : Fin 8 → ℕ := ![1, 1, 2, 3, 3, 4, 4, 8]

/-- Binomial Wedderburn block sizes `d_j = C(n, j)` (`0 ≤ j ≤ n`) of the generic blob algebra. -/
def blobDim (n : ℕ) (j : Fin (n + 1)) : ℕ := n.choose j.val

/-- Ballot Wedderburn block sizes `C(n, j) - C(n, j - 1)` (`0 ≤ j ≤ n / 2`) of generic
Temperley-Lieb `TL_k(n)`. -/
def ballotDim (n : ℕ) (j : Fin (n / 2 + 1)) : ℕ :=
  n.choose j.val - if j.val = 0 then 0 else n.choose (j.val - 1)

/-- The three dimension-preserving fusion multiplication tables on `[1, 4, 6, 4, 1]` with unit `0`,
indexed by `tag : Fin 3` (`0` and `1` self-dual; `2` swapping the two `4`-dimensional blocks). -/
def blob4FusionMul (tag : Fin 3) : Fin 5 → Fin 5 → Fin 5 → ℕ
  | ⟨0, _⟩, j => fun l => if l = j then 1 else 0
  | i, ⟨0, _⟩ => fun l => if l = i then 1 else 0
  | ⟨4, _⟩, ⟨4, _⟩ => ![1, 0, 0, 0, 0]
  | ⟨4, _⟩, j => fun l => if l = j then 1 else 0
  | i, ⟨4, _⟩ => fun l => if l = i then 1 else 0
  | ⟨1, _⟩, ⟨1, _⟩ =>
      if tag = 0 then ![1, 2, 1, 0, 1] else if tag = 1 then ![1, 1, 1, 1, 1] else ![0, 1, 2, 0, 0]
  | ⟨1, _⟩, ⟨2, _⟩ => ![0, 1, 2, 2, 0]
  | ⟨2, _⟩, ⟨1, _⟩ => ![0, 1, 2, 2, 0]
  | ⟨1, _⟩, ⟨3, _⟩ =>
      if tag = 0 then ![0, 0, 2, 1, 0] else if tag = 1 then ![0, 1, 2, 0, 0] else ![1, 1, 1, 1, 1]
  | ⟨3, _⟩, ⟨1, _⟩ =>
      if tag = 0 then ![0, 0, 2, 1, 0] else if tag = 1 then ![0, 1, 2, 0, 0] else ![1, 1, 1, 1, 1]
  | ⟨2, _⟩, ⟨2, _⟩ => ![1, 2, 3, 2, 1]
  | ⟨2, _⟩, ⟨3, _⟩ => ![0, 2, 2, 1, 0]
  | ⟨3, _⟩, ⟨2, _⟩ => ![0, 2, 2, 1, 0]
  | ⟨3, _⟩, ⟨3, _⟩ =>
      if tag = 0 then ![1, 1, 1, 1, 1] else if tag = 1 then ![1, 0, 1, 2, 1] else ![0, 0, 2, 1, 0]
  | _, _ => 0

/-- Mixed `GL(V)`-intertwiner subalgebra `End_{GL(V)}(V^{⊗ m} ⊗ V*)` of walled Brauer
`(m, 1)`-intertwiners. -/
noncomputable def MixedIntertwinerAlgebra (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] (m : ℕ) :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin m => V) ⊗[k] Module.Dual k V)) where
  carrier := {f | ∀ g : V ≃ₗ[k] V,
    f ∘ₗ TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) ∘ₗ f}
  one_mem' _ := rfl
  mul_mem' ha hb g := (LinearMap.comp_assoc _ _ _).trans
    ((congrArg (_ ∘ₗ ·) (hb g)).trans ((LinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (· ∘ₗ _) (ha g)).trans (LinearMap.comp_assoc _ _ _))))
  zero_mem' _ := (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm
  add_mem' ha hb g := (LinearMap.add_comp _ _ _).trans
    ((congrArg₂ (· + ·) (ha g) (hb g)).trans (LinearMap.comp_add _ _ _).symm)
  algebraMap_mem' c g := LinearMap.ext fun x =>
    (map_smul (TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
      (Module.Dual.transpose (R := k) g.symm.toLinearMap)) c x).symm

/-- Okada's fifth algebra `O_5 ≅ B_{4,1}(dim V)`, realized canonically as the `120`-dimensional
mixed `GL(V)`-intertwiner algebra `End_{GL(V)}(V^{⊗ 4} ⊗ V*)` for `dim_k V ≥ 5`. -/
noncomputable abbrev OkadaFifthAlgebra (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin 4 => V) ⊗[k] Module.Dual k V)) :=
  MixedIntertwinerAlgebra k V 4

/-- Generic Temperley-Lieb `SL(V)`-intertwiner subalgebra `End_{SL(V)}(V^{⊗ n})` for `dim_k V = 2`
(Kauffman loop parameter `-2`). -/
noncomputable def TemperleyLiebAlgebra (k : Type u) (V : Type v) [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (n : ℕ) :
    Subalgebra k (Module.End k (PiTensorProduct k (fun _ : Fin n => V))) where
  carrier := {f | ∀ g : V ≃ₗ[k] V, LinearMap.det g.toLinearMap = 1 →
    f ∘ₗ PiTensorProduct.map (fun _ : Fin n => g.toLinearMap) =
      PiTensorProduct.map (fun _ : Fin n => g.toLinearMap) ∘ₗ f}
  one_mem' _ _ := rfl
  mul_mem' ha hb g hg := (LinearMap.comp_assoc _ _ _).trans
    ((congrArg (_ ∘ₗ ·) (hb g hg)).trans ((LinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (· ∘ₗ _) (ha g hg)).trans (LinearMap.comp_assoc _ _ _))))
  zero_mem' _ _ := (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm
  add_mem' ha hb g hg := (LinearMap.add_comp _ _ _).trans
    ((congrArg₂ (· + ·) (ha g hg) (hb g hg)).trans (LinearMap.comp_add _ _ _).symm)
  algebraMap_mem' c g _ := LinearMap.ext fun x =>
    (map_smul (PiTensorProduct.map (fun _ : Fin n => g.toLinearMap)) c x).symm

/-- Permutation-relator submodule of `V^{⊗ n}` defining the `n`-th symmetric power `Sym^n(V)`. -/
def SymmetricPowerKernel (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] (n : ℕ) :
    Submodule k (PiTensorProduct k (fun _ : Fin n => V)) :=
  Submodule.span k {x | ∃ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    x = PiTensorProduct.tprod k (v ∘ σ) - PiTensorProduct.tprod k v}

/-- The `n`-th symmetric power `Sym^n(V) = V^{⊗ n} / SymmetricPowerKernel k V n`. -/
abbrev SymmetricPower (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] (n : ℕ) : Type (max u v) :=
  PiTensorProduct k (fun _ : Fin n => V) ⧸ SymmetricPowerKernel k V n

/-- Functorial action of `f : V →ₗ[k] V` on `Sym^n(V)`. -/
noncomputable def symmetricPowerEnd {k : Type u} {V : Type v} [CommRing k]
    [AddCommGroup V] [Module k V] (n : ℕ) (f : V →ₗ[k] V) :
    Module.End k (SymmetricPower k V n) :=
  Submodule.mapQ (SymmetricPowerKernel k V n) (SymmetricPowerKernel k V n)
    (PiTensorProduct.map (fun _ : Fin n => f))
    (Submodule.span_le.mpr fun _ ⟨σ, v, hx⟩ =>
      let heq : PiTensorProduct.map (fun _ : Fin n => f)
          (PiTensorProduct.tprod k (v ∘ σ) - PiTensorProduct.tprod k v) =
          PiTensorProduct.tprod k ((fun t => f (v t)) ∘ σ) -
            PiTensorProduct.tprod k (fun t => f (v t)) :=
        (map_sub (PiTensorProduct.map (fun _ : Fin n => f))
          (PiTensorProduct.tprod k (v ∘ σ)) (PiTensorProduct.tprod k v)).trans
          (congrArg₂ (· - ·) (PiTensorProduct.map_tprod (fun _ : Fin n => f) (v ∘ σ))
            (PiTensorProduct.map_tprod (fun _ : Fin n => f) v))
      hx.symm ▸ Submodule.mem_comap.mpr
        (heq.symm ▸ Submodule.subset_span ⟨σ, fun t => f (v t), rfl⟩))

/-- Generic Martin-Saleur blob `SL(V)`-intertwiner subalgebra
`End_{SL(V)}(V^{⊗ n} ⊗ Sym^n(V))` for `dim_k V = 2`. -/
noncomputable def BlobAlgebra (k : Type u) (V : Type v) [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (n : ℕ) :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin n => V) ⊗[k] SymmetricPower k V n)) where
  carrier := {f | ∀ g : V ≃ₗ[k] V, LinearMap.det g.toLinearMap = 1 →
    f ∘ₗ TensorProduct.map (PiTensorProduct.map (fun _ : Fin n => g.toLinearMap))
        (symmetricPowerEnd n g.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin n => g.toLinearMap))
        (symmetricPowerEnd n g.toLinearMap) ∘ₗ f}
  one_mem' _ _ := rfl
  mul_mem' ha hb g hg := (LinearMap.comp_assoc _ _ _).trans
    ((congrArg (_ ∘ₗ ·) (hb g hg)).trans ((LinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (· ∘ₗ _) (ha g hg)).trans (LinearMap.comp_assoc _ _ _))))
  zero_mem' _ _ := (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm
  add_mem' ha hb g hg := (LinearMap.add_comp _ _ _).trans
    ((congrArg₂ (· + ·) (ha g hg) (hb g hg)).trans (LinearMap.comp_add _ _ _).symm)
  algebraMap_mem' c g _ := LinearMap.ext fun x =>
    (map_smul (TensorProduct.map (PiTensorProduct.map (fun _ : Fin n => g.toLinearMap))
      (symmetricPowerEnd n g.toLinearMap)) c x).symm

/-- A Bohm-Nill-Szlachanyi (1999) weak Hopf algebra structure on a `k`-algebra `A`, extending its
given ring and `k`-algebra structures. -/
structure WeakHopfAlgebra (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [Algebra k A] where
  comul : A →ₗ[k] A ⊗[k] A
  counit : A →ₗ[k] k
  antipode : A →ₗ[k] A
  coassoc : TensorProduct.assoc k A A A ∘ₗ comul.rTensor A ∘ₗ comul = comul.lTensor A ∘ₗ comul
  left_counit : (TensorProduct.lid k A).toLinearMap ∘ₗ counit.rTensor A ∘ₗ comul = LinearMap.id
  right_counit : (TensorProduct.rid k A).toLinearMap ∘ₗ counit.lTensor A ∘ₗ comul = LinearMap.id
  comul_mul : ∀ x y : A, comul (x * y) = comul x * comul y
  comul_one_left :
    (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] comul 1) =
      comul.lTensor A (comul 1)
  comul_one_right :
    ((1 : A) ⊗ₜ[k] comul 1) * (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) =
      comul.lTensor A (comul 1)
  counit_mul_left : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map (counit ∘ₗ LinearMap.mulLeft k x)
      (counit ∘ₗ LinearMap.mulRight k z) (comul y))
  counit_mul_right : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map (counit ∘ₗ LinearMap.mulRight k z)
      (counit ∘ₗ LinearMap.mulLeft k x) (comul y))
  mul_antipode_right : ∀ x : A, LinearMap.mul' k A (antipode.lTensor A (comul x)) =
    TensorProduct.lid k A ((counit ∘ₗ LinearMap.mulRight k x).rTensor A (comul 1))
  mul_antipode_left : ∀ x : A, LinearMap.mul' k A (antipode.rTensor A (comul x)) =
    TensorProduct.rid k A ((counit ∘ₗ LinearMap.mulLeft k x).lTensor A (comul 1))
  antipode_triple : ∀ x : A, LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
    ((TensorProduct.assoc k A A A).symm
      (TensorProduct.map antipode (antipode.lTensor A ∘ₗ comul) (comul x)))) = antipode x

/-- Target counit `ε_t(x) = ∑ x_{(1)} S(x_{(2)}) = ∑ ε(1_{(1)} x) 1_{(2)}` of a weak Hopf algebra,
whose image `A_t` is the monoidal unit of `Rep(A)` under `a ▷ z = ε_t(a * z)`. -/
def WeakHopfAlgebra.targetCounit {k : Type u} {A : Type v} [CommSemiring k] [Semiring A]
    [Algebra k A]
    (W : WeakHopfAlgebra k A) : A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ W.antipode.lTensor A ∘ₗ W.comul

/-- The monoidal unit `(A_t, a ▷ z = ε_t(a * z))` of a weak Hopf algebra `W` is simple (the
weak-Hopf fusion axiom corresponding to simplicity of `1 ∈ Rep(A)`). -/
def WeakHopfAlgebra.HasSimpleUnit {k : Type u} {A : Type v} [CommSemiring k] [Semiring A]
    [Algebra k A]
    (W : WeakHopfAlgebra k A) : Prop :=
  (∃ x : A, W.targetCounit x ≠ 0) ∧
    ∀ S : Set A, (0 : A) ∈ S → (∀ x y : A, x ∈ S → y ∈ S → x + y ∈ S) →
      (∀ (c : k) (x : A), x ∈ S → c • x ∈ S) →
      (∀ x : A, x ∈ S → ∃ y : A, W.targetCounit y = x) →
      (∀ a x : A, x ∈ S → W.targetCounit (a * x) ∈ S) →
      (∀ x : A, x ∈ S → x = 0) ∨ ∀ y : A, W.targetCounit y ∈ S

/-- `A` admits a Bohm-Nill-Szlachanyi weak Hopf algebra with simple monoidal unit `A_t`. -/
def AdmitsSimpleUnitWeakHopfAlgebra (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [Algebra k A] : Prop :=
  ∃ W : WeakHopfAlgebra k A, W.HasSimpleUnit

/-- A rank-`r` unital Hermitian Verlinde character table: an `r × r` complex matrix `X` with
strictly positive column codegrees `codegree v > 0`, unit row `1`, conjugate-closed dual rows,
exact Hermitian column orthogonality `Xᴴ X = diag(codegree)`, and nonnegative integer Verlinde
fusion multiplicities `mult a b c = ∑_v X_{a,v} X_{b,v} conj(X_{c,v}) / codegree v`. -/
structure VerlindeTable (r : ℕ) where
  X : Fin r → Fin r → ℂ
  codegree : Fin r → ℝ
  mult : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  codegree_pos : ∀ v : Fin r, 0 < codegree v
  one_row : ∀ v : Fin r, X one v = 1
  dual_row : ∀ u v : Fin r, X (dual u) v = star (X u v)
  col_orth : ∀ v w : Fin r,
    ∑ u : Fin r, X u v * star (X u w) = if v = w then (codegree v : ℂ) else 0
  verlinde : ∀ a b c : Fin r,
    (mult a b c : ℂ) = ∑ v : Fin r, X a v * X b v * star (X c v) / (codegree v : ℂ)

/-- Explicit `8 × 8` integer Verlinde character matrix of the `120`-dimensional Kac-Takeuchi
Hopf structure on Okada's fifth algebra `O_5` (column `0` is `[1, 1, 2, 3, 3, 4, 4, 8]`). -/
def okadaFifthVerlindeMatrix : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, -1, 1, -1, 1, 1, -1],
    ![2, 2, 0, 2, 0, -1, -1, 0],
    ![3, 3, 1, -1, 1, 0, 0, -1],
    ![3, 3, -1, -1, -1, 0, 0, 1],
    ![4, -1, 2, 0, -1, -1, 1, 0],
    ![4, -1, -2, 0, 1, -1, 1, 0],
    ![8, -2, 0, 0, 0, 1, -1, 0]]

/-- Positive integer column codegrees `[120, 30, 12, 8, 6, 6, 6, 4]` of
`okadaFifthVerlindeMatrix`. -/
def okadaFifthCodegree : Fin 8 → ℕ := ![120, 30, 12, 8, 6, 6, 6, 4]

/-- **Theorem 1 (Non-cocommutative involutive Hopf structure on Okada's fifth algebra `O_5`).**
Over any field `k` of characteristic zero and any `k`-vector space `V` with `5 ≤ dim_k V`,
`OkadaFifthAlgebra k V = End_{GL(V)}(V^{⊗ 4} ⊗ V*)` has dimension `120`, Wedderburn decomposition
`k × k × M₂(k) × M₃(k) × M₃(k) × M₄(k) × M₄(k) × M₈(k)`, and admits a non-commutative,
non-cocommutative Hopf algebra structure with involutive antipode `S ∘ S = id` (realized via the
Kac-Takeuchi matched-pair bicrossed product `k^{C₅} ⋈ k[S₄]` of `S₅ = C₅ · S₄`). -/
theorem okadaFifth_hopf_and_wedderburn (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : 5 ≤ Module.finrank k V) :
    AdmitsHopfAlgebra k (OkadaFifthAlgebra k V) ∧
      Module.finrank k (OkadaFifthAlgebra k V) = 120 ∧
      Nonempty (OkadaFifthAlgebra k V ≃ₐ[k] MultiMatrix k okadaFifthDim) ∧
      (∃ a b : OkadaFifthAlgebra k V, a * b ≠ b * a) ∧
      ∃ H : HopfAlgebra k (OkadaFifthAlgebra k V),
        H.toAlgebra = (inferInstance : Algebra k (OkadaFifthAlgebra k V)) ∧
        (∀ x : OkadaFifthAlgebra k V,
          @HopfAlgebra.antipode k (OkadaFifthAlgebra k V) _ _ H.toHopfAlgebraStruct
            (@HopfAlgebra.antipode k (OkadaFifthAlgebra k V) _ _ H.toHopfAlgebraStruct x) = x) ∧
        ∃ x : OkadaFifthAlgebra k V,
          @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
            (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ≠
            @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x := by
  let eB : OkadaFifthAlgebra k V ≃ₐ[k] SymBicross k 3 := mixedAlgEquivBicross k V 3 hV
  let eM : OkadaFifthAlgebra k V ≃ₐ[k] MultiMatrix k okadaFifthDim :=
    eB.trans (symBicross5Wedderburn k)
  let _ : Ring (OkadaFifthAlgebra k V) := @Subalgebra.toRing k _ _
    (@Module.End.instRing k _ _ TensorProduct.addCommGroup _) _ (OkadaFifthAlgebra k V)
  obtain ⟨H, hA, hinv, hnc⟩ := hopfTransportFull eB
    (bcAntipode_involutive k (symMatchedPair 3))
    (symBicross_not_isCocomm k (by omega : 2 ≤ 3))
  have hdim : Module.finrank k (OkadaFifthAlgebra k V) = 120 := by
    rw [eM.toLinearEquiv.finrank_eq, mm_finrank]
    simp [Fin.sum_univ_eight, okadaFifthDim]
  have hnoncomm : ∃ a b : OkadaFifthAlgebra k V, a * b ≠ b * a := by
    have h02 : 0 < okadaFifthDim 2 := by simp [okadaFifthDim]
    have h12 : 1 < okadaFifthDim 2 := by simp [okadaFifthDim]
    let u : MultiMatrix k okadaFifthDim := mmEU (d := okadaFifthDim) 2 ⟨0, h02⟩ ⟨1, h12⟩
    let v : MultiMatrix k okadaFifthDim := mmEU (d := okadaFifthDim) 2 ⟨1, h12⟩ ⟨0, h02⟩
    refine ⟨eM.symm u, eM.symm v, fun h => ?_⟩
    have huv : u * v = v * u := by
      have h1 := congrArg eM h
      rwa [map_mul, map_mul, eM.apply_symm_apply, eM.apply_symm_apply] at h1
    have h00 := congrFun (congrFun (congrFun huv 2) ⟨0, h02⟩) ⟨0, h02⟩
    rw [mmEU_mul_same, mmEU_mul_same, if_pos rfl, if_pos rfl] at h00
    simp [mmEU] at h00
  obtain ⟨x, hx⟩ := hnc
  exact ⟨⟨H, hA⟩, hdim, ⟨eM⟩, hnoncomm, H, hA, hinv, x, by exact hx⟩

/-- **Theorem 2 (Okada's fifth algebra is genuinely non-group Hopf).**
Over any field `k` of characteristic zero and any `V` with `5 ≤ dim_k V`, `OkadaFifthAlgebra k V`
is not isomorphic as a `k`-algebra to ANY group algebra `k[G]` (even over `k̄`, no group `G` of
order `120` has irreducible character degrees `[1, 1, 2, 3, 3, 4, 4, 8]`). -/
theorem okadaFifth_not_groupAlgebra (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : 5 ≤ Module.finrank k V)
    (G : Type w) [Group G] :
    IsEmpty (OkadaFifthAlgebra k V ≃ₐ[k] MonoidAlgebra k G) :=
  ⟨fun e => (okada5_not_groupAlg k G).false
    (((mixedAlgEquivBicross k V 3 hV).trans (symBicross5Wedderburn k)).symm.trans e)⟩

/-- **Theorem 3 (Infinite mixed-intertwiner Hopf family and sharp group-algebra dichotomy).**
For every `n ≥ 2` and `n ≤ dim_k V`, `MixedIntertwinerAlgebra k V (n - 1)` (`≅ k^{C_n} ⋈ k[S_{n-1}]`
`≅ k[S_{n-1}] × M_{n-1}(k[S_{n-2}])`) has dimension `n!`, admits an involutive Hopf algebra
structure (non-cocommutative for all `n ≥ 4`), satisfies `≃ₐ[k] k[S_n]` for `n ∈ {2, 3, 4}`, is
not isomorphic to any `k[G]` at `n = 5` (Theorem 2), and for all `n ≥ 6` any group `G` with
`MixedIntertwinerAlgebra k V (n - 1) ≃ₐ[k] k[G]` is finite non-solvable of order `n!` with
`|G / [G, G]| = 2`. -/
theorem mixedIntertwiner_hopf_and_group_dichotomy (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {n : ℕ} (hn : 2 ≤ n)
    (hV : n ≤ Module.finrank k V) :
    AdmitsHopfAlgebra k (MixedIntertwinerAlgebra k V (n - 1)) ∧
      Module.finrank k (MixedIntertwinerAlgebra k V (n - 1)) = n.factorial ∧
      (4 ≤ n → ∃ H : HopfAlgebra k (MixedIntertwinerAlgebra k V (n - 1)),
        H.toAlgebra = (inferInstance : Algebra k (MixedIntertwinerAlgebra k V (n - 1))) ∧
        (∀ x, @HopfAlgebra.antipode k _ _ _ H.toHopfAlgebraStruct
          (@HopfAlgebra.antipode k _ _ _ H.toHopfAlgebraStruct x) = x) ∧
        ∃ x, @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
          (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ≠
          @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ∧
      (n ≤ 4 → Nonempty (MixedIntertwinerAlgebra k V (n - 1) ≃ₐ[k]
        MonoidAlgebra k (Equiv.Perm (Fin n)))) ∧
      (6 ≤ n → ∀ (G : Type w) [Group G],
        Nonempty (MixedIntertwinerAlgebra k V (n - 1) ≃ₐ[k] MonoidAlgebra k G) →
        Finite G ∧ Nat.card G = n.factorial ∧
          Nat.card (G ⧸ commutator G) = 2 ∧ ¬Group.IsSolvable G) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hV' : m + 2 ≤ Module.finrank k V := hV
  let A := MixedIntertwinerAlgebra k V (m + 1)
  let eB : A ≃ₐ[k] SymBicross k m :=
    mixedAlgEquivBicross k V m hV'
  have hHopf : AdmitsHopfAlgebra k A :=
    hasHopf_of_algEquiv_inst eB
  have hfr : Module.finrank k A = (m + 2).factorial :=
    eB.toLinearEquiv.finrank_eq.trans (symBicross_finrank k m)
  let _ : Ring A := @Subalgebra.toRing k _ _
    (@Module.End.instRing k _ _ TensorProduct.addCommGroup _) _ A
  have hnc := fun h4 : 4 ≤ m + 2 => hopfTransportFull eB
    (bcAntipode_involutive k (symMatchedPair m)) (symBicross_not_isCocomm k (by omega))
  have hle4 : m + 2 ≤ 4 → Nonempty (A ≃ₐ[k]
      MonoidAlgebra k (Equiv.Perm (Fin (m + 2)))) := fun h4 => by
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl | rfl
    · exact ⟨eB.trans (symBicross2EquivGroup k)⟩
    · exact ⟨eB.trans (symBicross3EquivGroup k)⟩
    · exact ⟨eB.trans (symBicross4EquivGroup k)⟩
  have hge6 : 6 ≤ m + 2 → ∀ (G : Type w) [Group G],
      Nonempty (A ≃ₐ[k] MonoidAlgebra k G) →
      Finite G ∧ Nat.card G = (m + 2).factorial ∧
        Nat.card (G ⧸ commutator G) = 2 ∧ ¬Group.IsSolvable G :=
    fun h6 G _ ⟨eG⟩ => symBicross_ge6_group k (by omega) G (eB.symm.trans eG)
  exact ⟨hHopf, hfr, hnc, hle4, hge6⟩

/-- **Theorem 4 (Blob algebra Wedderburn decomposition and sharp fusion-ring classification).**
For `dim_k V = 2` over a characteristic-zero field `k`, `BlobAlgebra k V n` has dimension
`C(2n, n)` and `BlobAlgebra k V n ≃ₐ[k] ∏_{j=0}^n M_{C(n,j)}(k)`. Its dimension vector
`blobDim n` admits a dimension-preserving fusion ring if and only if `n ∈ {0, 1, 2, 4}`; at the
sporadic degree `n = 4` (`[1, 4, 6, 4, 1]`, dimension `70`) there are precisely three fusion-ring
structures with unit index `0` (all commutative), given by `blob4FusionMul tag` (`tag : Fin 3`). -/
theorem blobAlgebra_wedderburn_and_fusion_iff (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : Module.finrank k V = 2) :
    (∀ n : ℕ, Nonempty (BlobAlgebra k V n ≃ₐ[k] MultiMatrix k (blobDim n)) ∧
      Module.finrank k (BlobAlgebra k V n) = (2 * n).choose n ∧
      ((∃ F : FusionRing (n + 1), F.IsDimPreserving (blobDim n)) ↔
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4)) ∧
    (∀ tag : Fin 3, ∃ F : FusionRing 5, F.IsDimPreserving (blobDim 4) ∧ F.one = 0 ∧
      F.mul = blob4FusionMul tag ∧ ∀ i j l, F.mul i j l = F.mul j i l) ∧
    (Function.Injective blob4FusionMul) ∧
    (∀ F : FusionRing 5, F.IsDimPreserving (blobDim 4) → F.one = 0 →
      ∃ tag : Fin 3, F.mul = blob4FusionMul tag) := by
  refine ⟨fun n => ?_, fun tag => ?_, fun t₁ t₂ h => ?_, fun F hF h1 => ?_⟩
  · let e : BlobAlgebra k V n ≃ₐ[k] MultiMatrix k (blobDim n) :=
      (subalgCommEquiv _ (BlobAlgebra k V n) fun _ => Iff.rfl).trans (blobAlgEquiv k V hV n)
    refine ⟨⟨e⟩, ?_, ?_⟩
    · rw [e.toLinearEquiv.finrank_eq, mm_finrank]; exact blobDims_sum_sq n
    · exact (⟨fun ⟨F, h⟩ => ⟨⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩, h⟩,
        fun ⟨F, h⟩ => ⟨⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩, h⟩⟩ :
        (∃ F : FusionRing _, F.IsDimPreserving _) ↔ _).trans (blob_fRing_iff n)
  · refine ⟨let B := blob4FRing tag
      ⟨B.1, B.2, B.3, B.4, B.5, B.6, B.7, B.8, B.9⟩,
      blob4FRing_dimPres tag, rfl, ?_, blob4Mul_comm tag⟩
    funext i j l; fin_cases tag <;> fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl
  · have h0 : blob4FusionMul t₁ 1 1 0 = blob4FusionMul t₂ 1 1 0 := by rw [h]
    have h1 : blob4FusionMul t₁ 1 1 1 = blob4FusionMul t₂ 1 1 1 := by rw [h]
    have ev0 : ∀ t : Fin 3, blob4FusionMul t 1 1 0 = if t = 0 then 1 else if t = 1 then 1 else 0 :=
      fun t => by fin_cases t <;> rfl
    have ev1 : ∀ t : Fin 3, blob4FusionMul t 1 1 1 = if t = 0 then 2 else 1 :=
      fun t => by fin_cases t <;> rfl
    rw [ev0, ev0] at h0; rw [ev1, ev1] at h1
    fin_cases t₁ <;> fin_cases t₂ <;> simp_all
  · obtain ⟨tag, htag⟩ := blob4_fRing_classify (⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩) hF h1
    refine ⟨tag, ?_⟩
    have hm : F.mul = blob4Mul tag := congrArg FRing.mul htag
    rw [hm]; funext i j l; fin_cases tag <;> fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl

/-- **Theorem 5 (Sharp Hopf classification for generic blob algebras, eliminating `Blob_k(4)`).**
For `dim_k V = 2` over a characteristic-zero field `k`, `BlobAlgebra k V n` admits a Hopf algebra
structure over `k` if and only if `n ≤ 2`; in particular, despite admitting three distinct
commutative fusion rings and two cyclotomic/quadratic Verlinde tables, the `70`-dimensional
sporadic algebra `BlobAlgebra k V 4` admits NO Hopf algebra structure over `k` (nor over `k̄`). -/
theorem blobAlgebra_admitsHopf_iff (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : Module.finrank k V = 2) :
    (∀ n : ℕ, AdmitsHopfAlgebra k (BlobAlgebra k V n) ↔ n ≤ 2) ∧
      ¬AdmitsHopfAlgebra k (BlobAlgebra k V 4) := by
  have hiff : ∀ n : ℕ, AdmitsHopfAlgebra k (BlobAlgebra k V n) ↔ n ≤ 2 := fun n => by
    let e :=
      (subalgCommEquiv _ (BlobAlgebra k V n) fun _ => Iff.rfl).trans (blobAlgEquiv k V hV n)
    exact (hasHopf_algEquiv_iff e).trans (blob_hasHopf_iff k n)
  exact ⟨hiff, fun h4 => absurd ((hiff 4).mp h4) (by omega)⟩

/-- **Theorem 6 (Sharp Wedderburn, fusion-ring, and Hopf classification for generic `TL_k(n)`).**
For `dim_k V = 2` over a characteristic-zero field `k`, `TemperleyLiebAlgebra k V n` has Catalan
dimension `C_n = C(2n, n) / (n + 1)` and `≃ₐ[k] ∏_{j=0}^{⌊n/2⌋} M_{ballotDim n j}(k)`, and BOTH
dimension-preserving fusion rings and Hopf algebra structures exist if and only if `n ≤ 2`. -/
theorem temperleyLieb_wedderburn_fusion_and_hopf_iff (k : Type u) (V : Type v) [Field k]
    [CharZero k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (hV : Module.finrank k V = 2) (n : ℕ) :
    Nonempty (TemperleyLiebAlgebra k V n ≃ₐ[k] MultiMatrix k (ballotDim n)) ∧
      Module.finrank k (TemperleyLiebAlgebra k V n) = (2 * n).choose n / (n + 1) ∧
      ((∃ F : FusionRing (n / 2 + 1), F.IsDimPreserving (ballotDim n)) ↔ n ≤ 2) ∧
      (AdmitsHopfAlgebra k (TemperleyLiebAlgebra k V n) ↔ n ≤ 2) := by
  let e : TemperleyLiebAlgebra k V n ≃ₐ[k] MultiMatrix k (ballotDim n) :=
      (subalgCommEquiv _ (TemperleyLiebAlgebra k V n) fun _ => Iff.rfl).trans
        (tlAlgEquiv k V hV n)
  refine ⟨⟨e⟩, ?_, (⟨fun ⟨F, h⟩ => ⟨⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩, h⟩,
        fun ⟨F, h⟩ => ⟨⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩, h⟩⟩ :
        (∃ F : FusionRing _, F.IsDimPreserving _) ↔ _).trans (tl_fRing_iff n), ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, mm_finrank]; exact ballotDims_sum_sq n
  · exact (hasHopf_algEquiv_iff e).trans (tl_hasHopf_iff k n)

/-- **Theorem 7 (Character-count divisibility obstruction for split semisimple Hopf algebras).**
If a finite multimatrix algebra `∏ᵢ M_{dᵢ}(k)` over a characteristic-zero field `k` admits a Hopf
algebra structure, the number of `1`-dimensional blocks `|G(A*)|` divides the total dimension
`∑ᵢ dᵢ²` (for instance excluding any Hopf structure on `k × k × M₃(k)` of dimension `11` or
`k × k × k × M₂(k)` of dimension `7`, via the winding-automorphism trace dichotomy). -/
theorem multimatrix_character_count_dvd_finrank (k : Type u) [Field k] [CharZero k]
    {r : ℕ} (d : Fin r → ℕ) (h : AdmitsHopfAlgebra k (MultiMatrix k d)) :
    Fintype.card {i : Fin r // d i = 1} ∣ ∑ i : Fin r, d i ^ 2 :=
  mm_card_one_dvd_finrank d h

/-- **Theorem 8 (Universal Multiplicity-One Rigidity for Bohm-Nill-Szlachanyi Weak Hopf Algebras).**
Over ANY field `k` (arbitrary characteristic, no finite-dimensionality or semisimplicity assumed),
every weak Hopf algebra `W` on `A` whose monoidal unit `A_t` is simple and which admits at least
one `1`-dimensional representation `χ : A →ₐ[k] k` satisfies `Δ(1) = 1 ⊗ 1` and induces a genuine
Hopf algebra structure on `A`. -/
theorem simpleUnit_weakHopf_rigidity (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    (W : WeakHopfAlgebra k A) (hS : W.HasSimpleUnit) (χ : A →ₐ[k] k) :
    W.comul 1 = 1 ⊗ₜ[k] 1 ∧ AdmitsHopfAlgebra k A := by
  have hat : ∀ x : A, LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm
        (TensorProduct.map W.antipode (TensorProduct.map LinearMap.id W.antipode)
          (W.comul.lTensor A (W.comul x))))) = W.antipode x := fun x => by
    have hmap : TensorProduct.map W.antipode (TensorProduct.map LinearMap.id W.antipode)
        (W.comul.lTensor A (W.comul x)) =
        TensorProduct.map W.antipode (W.antipode.lTensor A ∘ₗ W.comul) (W.comul x) :=
      TensorProduct.inductionOn (W.comul x) (fun _ _ => rfl)
        (fun _ _ h1 h2 => by rw [map_add, map_add, map_add, h1, h2])
    rw [hmap]; exact W.antipode_triple x
  let W' : WHA k A := ⟨W.comul, W.counit, W.antipode, W.coassoc, W.left_counit, W.right_counit,
    W.comul_mul, W.comul_one_left, W.comul_one_right, W.counit_mul_left, W.counit_mul_right,
    W.mul_antipode_right, W.mul_antipode_left, hat⟩
  obtain ⟨h1, hH⟩ := wha_rigidity_of_char W'
    ⟨by obtain ⟨x, hx⟩ := hS.1
        refine ⟨⟨0, 0, map_zero _⟩, ⟨whaEpsT W' x, x, rfl⟩, fun h => hx ?_⟩
        exact (W.mul_antipode_right x).trans (congrArg Subtype.val h).symm,
      whaSimpleUnit_of_set W' W.targetCounit (fun y => (W.mul_antipode_right y).symm) hS.2⟩ χ
  exact ⟨h1, hH⟩

/-- **Theorem 9 (Complete weak Hopf algebra dichotomy for intertwiner algebras).**
Over any field `k` of characteristic zero:
(1) Every generic `TL_k(n)` and `Blob_k(n)` (`dim_k V = 2`) admits a BNS weak Hopf algebra
    structure with involutive antipode;
(2) `TemperleyLiebAlgebra k V n` admits a simple-unit (fusion) weak Hopf algebra iff `n ≤ 2`
    (in particular the un-truncated `14`-dimensional `TL_k(4) ≅ k × M₃(k) × M₂(k)` admits NONE);
(3) `BlobAlgebra k V n` admits a simple-unit weak Hopf algebra iff `n ≤ 2` (in particular
    `Blob_k(4)` admits NONE);
(4) `MixedIntertwinerAlgebra k V (n - 1)` admits a simple-unit weak Hopf algebra for every
    `2 ≤ n ≤ dim_k V`. -/
theorem intertwiner_weakHopf_classification (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] :
    (Module.finrank k V = 2 →
      (∀ n : ℕ, (∃ W : WeakHopfAlgebra k (TemperleyLiebAlgebra k V n),
          W.antipode.comp W.antipode = LinearMap.id) ∧
        (AdmitsSimpleUnitWeakHopfAlgebra k (TemperleyLiebAlgebra k V n) ↔ n ≤ 2)) ∧
      (∀ n : ℕ, (∃ W : WeakHopfAlgebra k (BlobAlgebra k V n),
          W.antipode.comp W.antipode = LinearMap.id) ∧
        (AdmitsSimpleUnitWeakHopfAlgebra k (BlobAlgebra k V n) ↔ n ≤ 2))) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ Module.finrank k V →
      AdmitsSimpleUnitWeakHopfAlgebra k (MixedIntertwinerAlgebra k V (n - 1))) := by
  let mkW : ∀ {A : Type (max u v)} [Ring A] [Algebra k A], WHA k A → WeakHopfAlgebra k A :=
    fun {A} _ _ W =>
    ⟨W.comul, W.counit, W.antipode, W.coassoc, W.left_counit, W.right_counit, W.comul_mul,
      W.comul_one_left, W.comul_one_right, W.counit_mul_left, W.counit_mul_right,
      W.mul_antipode_right, W.mul_antipode_left, fun x => by
        have hm : TensorProduct.map W.antipode (W.antipode.lTensor A ∘ₗ W.comul) (W.comul x) =
            TensorProduct.map W.antipode (TensorProduct.map LinearMap.id W.antipode)
              (W.comul.lTensor A (W.comul x)) :=
          TensorProduct.inductionOn (W.comul x) (fun _ _ => rfl)
            (fun _ _ a b => by rw [map_add, map_add, map_add, a, b])
        rw [hm]; exact W.antipode_triple x⟩
  have ofSU : ∀ {A : Type (max u v)} [Ring A] [Algebra k A] (W : WHA k A),
      whaSimpleUnit W → (mkW W).HasSimpleUnit := fun W h =>
    whaSimpleUnit_to_set W (mkW W).targetCounit (fun y => ((mkW W).mul_antipode_right y).symm) h
  refine ⟨fun hV => ⟨fun n => ?_, fun n => ?_⟩, fun n hn hV => ?_⟩
  · let e := (subalgCommEquiv _ (TemperleyLiebAlgebra k V n) fun _ => Iff.rfl).trans
      (tlAlgEquiv k V hV n)
    let pg := multiMatPairGroupoidWHA k (ballotDim n)
    let _ : Ring (TemperleyLiebAlgebra k V n) := Subalgebra.toRing _
    let tr := whaTransport e.symm pg.1
    refine ⟨⟨mkW tr.1, tr.2.2 pg.2⟩, fun ⟨W, hS⟩ => ?_, fun hn => ?_⟩
    · have h0 : ballotDim n 0 = 1 := by simp [ballotDim]
      exact ((temperleyLieb_wedderburn_fusion_and_hopf_iff k V hV n).2.2.2).mp
        (simpleUnit_weakHopf_rigidity k _ W hS ((mmCharOfOne h0).comp e.toAlgHom)).2
    · obtain ⟨H, hAr⟩ := ((temperleyLieb_wedderburn_fusion_and_hopf_iff k V hV n).2.2.2).mpr hn
      have hnt : Nontrivial (TemperleyLiebAlgebra k V n) :=
        @Equiv.nontrivial _ _ e.toEquiv (mm_nontrivial_of_pos (ballotDims_pos n 0))
      let w := @whaOfHopf k _ _ _ _ hnt H hAr
      exact ⟨mkW w.1, ofSU w.1 w.2⟩
  · let e := (subalgCommEquiv _ (BlobAlgebra k V n) fun _ => Iff.rfl).trans (blobAlgEquiv k V hV n)
    let pg := multiMatPairGroupoidWHA k (blobDim n)
    let _ : Ring (BlobAlgebra k V n) := @Subalgebra.toRing k _ _
      (@Module.End.instRing k _ _ TensorProduct.addCommGroup _) _ (BlobAlgebra k V n)
    let tr := whaTransport e.symm pg.1
    refine ⟨⟨mkW tr.1, tr.2.2 pg.2⟩, fun ⟨W, hS⟩ => ?_, fun hn => ?_⟩
    · have h0 : blobDim n 0 = 1 := by simp [blobDim]
      exact ((blobAlgebra_admitsHopf_iff k V hV).1 n).mp
        (simpleUnit_weakHopf_rigidity k _ W hS ((mmCharOfOne h0).comp e.toAlgHom)).2
    · obtain ⟨H, hAr⟩ := ((blobAlgebra_admitsHopf_iff k V hV).1 n).mpr hn
      have hnt : Nontrivial (BlobAlgebra k V n) :=
        @Equiv.nontrivial _ _ e.toEquiv (mm_nontrivial_of_pos (blobDims_pos n 0))
      let w := @whaOfHopf k _ _ _ _ hnt H hAr
      exact ⟨mkW w.1, ofSU w.1 w.2⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let eB : MixedIntertwinerAlgebra k V (m + 1) ≃ₐ[k] SymBicross k m :=
      mixedAlgEquivBicross k V m hV
    let _ : Ring (MixedIntertwinerAlgebra k V (m + 1)) := @Subalgebra.toRing k _ _
      (@Module.End.instRing k _ _ TensorProduct.addCommGroup _) _
      (MixedIntertwinerAlgebra k V (m + 1))
    obtain ⟨H, hAr, _, _⟩ := hopfTransportInv eB (bcAntipode_involutive k (symMatchedPair m))
    have hbc : Nontrivial (SymBicross k m) :=
      ⟨⟨0⟩, ⟨fun _ => 1⟩, fun h => zero_ne_one (congrFun (congrArg Bicross.val h) (1, 1))⟩
    have hnt : Nontrivial (MixedIntertwinerAlgebra k V (m + 1)) :=
      @Equiv.nontrivial _ _ eB.toEquiv hbc
    let w := @whaOfHopf k _ _ _ _ hnt H hAr
    exact ⟨mkW w.1, ofSU w.1 w.2⟩

/-- **Theorem 10 (Exact `8 × 8` integer Verlinde character table of Okada's fifth algebra `O_5`).**
The explicit integer matrix `okadaFifthVerlindeMatrix` with column codegrees
`okadaFifthCodegree = [120, 30, 12, 8, 6, 6, 6, 4]` and zeroth column `[1, 1, 2, 3, 3, 4, 4, 8]`
forms a self-dual rank-`8` `VerlindeTable`, satisfies weighted row orthogonality
`∑_v X_{a,v} X_{b,v} / z_v = δ_{a,b}`, and its nonnegative integer Verlinde multiplicities define
a commutative self-dual dimension-preserving `FusionRing 8` on `okadaFifthDim`. -/
theorem okadaFifth_integer_verlinde_table :
    ∃ (T : VerlindeTable 8) (F : FusionRing 8),
      (∀ u v : Fin 8, T.X u v = (okadaFifthVerlindeMatrix u v : ℂ)) ∧
      (∀ v : Fin 8, T.codegree v = (okadaFifthCodegree v : ℝ)) ∧
      (∀ u : Fin 8, T.X u 0 = (okadaFifthDim u : ℂ)) ∧
      T.one = 0 ∧ T.dual = id ∧
      (∀ a b : Fin 8,
        ∑ v : Fin 8, T.X a v * star (T.X b v) / (T.codegree v : ℂ) = if a = b then 1 else 0) ∧
      F.mul = T.mult ∧ F.one = 0 ∧ F.dual = id ∧
      (∀ a b c : Fin 8, F.mul a b c = F.mul b a c) ∧
      F.IsDimPreserving okadaFifthDim := by
  let T : VerlindeTable 8 := ⟨f5VTable.1, f5VTable.2, f5VTable.3, f5VTable.4, f5VTable.5,
    f5VTable.6, f5VTable.7, f5VTable.8, f5VTable.9, f5VTable.10⟩
  let Fp := vTableFRing f5VTable
  have hcol0 : ∀ u : Fin 8, f5VTable.X u 0 = (okadaFifthDim u : ℂ) := fun u => by
    fin_cases u <;> rfl
  refine ⟨T, ⟨Fp.1.1, Fp.1.2, Fp.1.3, Fp.1.4, Fp.1.5, Fp.1.6, Fp.1.7, Fp.1.8, Fp.1.9⟩,
    fun _ _ => rfl, fun _ => rfl, hcol0, rfl, rfl,
    vTable_row_orth f5VTable, Fp.2.1, Fp.2.2.1, Fp.2.2.2.1, Fp.2.2.2.2.1,
    Fp.2.2.2.2.2 okadaFifthDim 0 hcol0⟩

/-- **Theorem 11 (Universal Chebyshev-Verlinde tables, sporadic `Blob(4)` tables, and unweighted
row-orthogonality classification).**
(1) For every `m : ℕ`, the `SU(2)_m` Chebyshev character table
    `X_{u,v} = sin((u+1)(v+1)π/(m+2)) / sin((v+1)π/(m+2))` with codegrees
    `z_v = (m+2) / (2 sin²((v+1)π/(m+2)))` is a real self-dual `VerlindeTable (m + 1)` with
    truncated Clebsch-Gordan multiplicities and weighted row orthogonality;
(2) `ballotDim n` occurs as a column of a `VerlindeTable (n / 2 + 1)` iff `n ≤ 2`, while
    `blobDim n` occurs as a column of a `VerlindeTable (n + 1)` iff `n ∈ {0, 1, 2, 4}`; at `n = 4`
    (`[1, 4, 6, 4, 1]`) there exist BOTH a real self-dual table over `ℚ(√2)` and a non-self-dual
    Hermitian table over `ℚ(√(-7))` with purely integer codegrees `[70, 2, 5, 7, 7]`;
(3) A rank-`r` (`r ≥ 1`) self-dual `VerlindeTable r` satisfies unweighted row orthogonality
    `X Xᴴ = r I` if and only if `r = 2^a` is a power of `2` (so codegree weighting `1 / z_v` is
    necessary even for `S₃` at `r = 3` and `O_5` at `r = 8` for non-abelian tables). -/
theorem verlinde_chebyshev_classical_and_unweighted_iff :
    (∀ m : ℕ, ∃ T : VerlindeTable (m + 1), T.one = 0 ∧ T.dual = id ∧
      (∀ u v : Fin (m + 1), T.X u v =
        ((Real.sin (((u.val + 1 : ℕ) : ℝ) *
            (((v.val + 1 : ℕ) : ℝ) * Real.pi / ((m + 2 : ℕ) : ℝ)))
          / Real.sin (((v.val + 1 : ℕ) : ℝ) * Real.pi / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) ∧
      (∀ v : Fin (m + 1), T.codegree v =
        ((m + 2 : ℕ) : ℝ) /
          (2 * Real.sin (((v.val + 1 : ℕ) : ℝ) * Real.pi / ((m + 2 : ℕ) : ℝ)) ^ 2)) ∧
      (∀ a b : Fin (m + 1),
        ∑ v, T.X a v * star (T.X b v) / (T.codegree v : ℂ) = if a = b then 1 else 0)) ∧
    (∀ n : ℕ, (∃ (T : VerlindeTable (n / 2 + 1)) (v₀ : Fin (n / 2 + 1)),
      ∀ u, T.X u v₀ = (ballotDim n u : ℂ)) ↔ n ≤ 2) ∧
    (∀ n : ℕ, (∃ (T : VerlindeTable (n + 1)) (v₀ : Fin (n + 1)),
      ∀ u, T.X u v₀ = (blobDim n u : ℂ)) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4) ∧
    ((∃ T : VerlindeTable 5, T.dual = id ∧ (∀ u, T.X u 0 = (blobDim 4 u : ℂ)) ∧
        (∀ u v, (T.X u v).im = 0) ∧ T.mult = blob4FusionMul 0) ∧
     (∃ T : VerlindeTable 5, T.dual ≠ id ∧ (∀ u, T.X u 0 = (blobDim 4 u : ℂ)) ∧
        T.codegree = ![70, 2, 5, 7, 7] ∧ T.mult = blob4FusionMul 2)) ∧
    (∀ r : ℕ, 1 ≤ r →
      ((∃ T : VerlindeTable r, T.dual = id ∧
        ∀ u u' : Fin r, ∑ v : Fin r, T.X u v * star (T.X u' v) = if u = u' then (r : ℂ) else 0) ↔
        ∃ a : ℕ, r = 2 ^ a)) := by
  let mkV : ∀ {r}, VTable r → VerlindeTable r := fun T =>
    ⟨T.1, T.2, T.3, T.4, T.5, T.6, T.7, T.8, T.9, T.10⟩
  have hv1 : ∃ T : VerlindeTable 1, ∀ u : Fin 1, T.X u 0 = 1 :=
    ⟨⟨fun _ _ => 1, fun _ => 1, fun _ _ _ => 1, 0, id, fun _ => one_pos, fun _ => rfl,
      fun _ _ => by simp, fun v w => by fin_cases v; fin_cases w; simp,
      fun _ _ _ => by simp⟩, fun _ => rfl⟩
  have hv2 : ∃ T : VerlindeTable 2, ∀ u : Fin 2, T.X u 0 = 1 :=
    ⟨⟨![![1, 1], ![1, -1]], ![2, 2], fun a b c => if a + b = c then 1 else 0, 0, id,
      fun v => by fin_cases v <;> norm_num, fun v => by fin_cases v <;> rfl,
      fun u v => by fin_cases u <;> fin_cases v <;> simp,
      fun v w => by fin_cases v <;> fin_cases w <;> simp [Fin.sum_univ_two] <;> norm_num,
      fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [Fin.sum_univ_two] <;> norm_num⟩,
     fun u => by fin_cases u <;> rfl⟩
  refine ⟨fun m => ⟨mkV (su2VTable m), rfl, rfl, fun u v => by
      change ((Real.sin (((u.val + 1 : ℕ) : ℝ) * (Real.pi * ((v.val + 1 : ℕ) : ℝ) /
        ((m + 2 : ℕ) : ℝ))) / Real.sin (Real.pi * ((v.val + 1 : ℕ) : ℝ) /
        ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) = _
      push_cast; exact congrArg₂ (· / ·) (congrArg Complex.sin (by ring))
        (congrArg Complex.sin (by ring)),
    fun v => by
      change ((m + 2 : ℕ) : ℝ) / (2 * Real.sin (Real.pi * ((v.val + 1 : ℕ) : ℝ) /
        ((m + 2 : ℕ) : ℝ)) ^ 2) = _
      rw [mul_comm Real.pi],
      vTable_row_orth (su2VTable m)⟩,
    fun n => ⟨fun ⟨T, v₀, hv⟩ => (tl_fRing_iff n).mp
      (let Tv : VTable _ := ⟨T.1, T.2, T.3, T.4, T.5, T.6, T.7, T.8, T.9, T.10⟩
       ⟨(vTableFRing Tv).1, (vTableFRing Tv).2.2.2.2.2 _ v₀ hv⟩),
      fun hn => ?_⟩,
    fun n => ⟨fun ⟨T, v₀, hv⟩ => (blob_fRing_iff n).mp
      (let Tv : VTable _ := ⟨T.1, T.2, T.3, T.4, T.5, T.6, T.7, T.8, T.9, T.10⟩
       ⟨(vTableFRing Tv).1, (vTableFRing Tv).2.2.2.2.2 _ v₀ hv⟩),
      fun hn => ?_⟩,
    ⟨?_, ?_⟩,
    fun r hr => ?_⟩
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨hv1.choose, 0, fun u => by rw [hv1.choose_spec u]; fin_cases u; simp [ballotDim]⟩
    · exact ⟨hv1.choose, 0, fun u => by rw [hv1.choose_spec u]; fin_cases u; simp [ballotDim]⟩
    · obtain ⟨T2, hT2⟩ := hv2
      exact ⟨T2, 0, fun u => by fin_cases u <;> simp [hT2, ballotDim, Nat.choose]⟩
  · rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨hv1.choose, 0, fun u => by rw [hv1.choose_spec u]; fin_cases u; simp [blobDim]⟩
    · obtain ⟨T2, hT2⟩ := hv2
      exact ⟨T2, 0, fun u => by fin_cases u <;> simp [hT2, blobDim]⟩
    · exact ⟨mkV s3VTable, 0,
        fun u => by fin_cases u <;> simp [mkV, blobDim, s3VTable]⟩
    · exact ⟨mkV blob4RealVTable, 0, fun u => by
        fin_cases u <;> simp [mkV, blobDim, blob4RealVTable, Nat.choose]⟩
  · refine ⟨mkV blob4RealVTable, rfl,
      fun u => by fin_cases u <;> simp [mkV, blobDim, blob4RealVTable, Nat.choose],
      fun u v => by fin_cases u <;> fin_cases v <;> simp [mkV, blob4RealVTable], ?_⟩
    funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl
  · refine ⟨mkV blob4IntCodegVTable,
      fun h => by have := congrFun h 1; simp [mkV, blob4IntCodegVTable, blob4Dual] at this,
      fun u => by fin_cases u <;> simp [mkV, blobDim, blob4IntCodegVTable, Nat.choose], rfl, ?_⟩
    funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl
  · exact ⟨fun ⟨T, hd, ho⟩ => (verlinde_unweighted_row_iff r hr).mp
        ⟨⟨T.1, T.2, T.3, T.4, T.5, T.6, T.7, T.8, T.9, T.10⟩, hd, ho⟩,
      fun ha => let ⟨T, hd, ho⟩ := (verlinde_unweighted_row_iff r hr).mpr ha
        ⟨mkV T, hd, ho⟩⟩

end Mathoverflow424869

end
