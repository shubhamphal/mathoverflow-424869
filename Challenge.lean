module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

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
  sorry

/-- **Theorem 2 (Okada's fifth algebra is genuinely non-group Hopf).**
Over any field `k` of characteristic zero and any `V` with `5 ≤ dim_k V`, `OkadaFifthAlgebra k V`
is not isomorphic as a `k`-algebra to ANY group algebra `k[G]` (even over `k̄`, no group `G` of
order `120` has irreducible character degrees `[1, 1, 2, 3, 3, 4, 4, 8]`). -/
theorem okadaFifth_not_groupAlgebra (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : 5 ≤ Module.finrank k V)
    (G : Type w) [Group G] :
    IsEmpty (OkadaFifthAlgebra k V ≃ₐ[k] MonoidAlgebra k G) := by
  sorry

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
  sorry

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
  sorry

/-- **Theorem 5 (Sharp Hopf classification for generic blob algebras, eliminating `Blob_k(4)`).**
For `dim_k V = 2` over a characteristic-zero field `k`, `BlobAlgebra k V n` admits a Hopf algebra
structure over `k` if and only if `n ≤ 2`; in particular, despite admitting three distinct
commutative fusion rings and two cyclotomic/quadratic Verlinde tables, the `70`-dimensional
sporadic algebra `BlobAlgebra k V 4` admits NO Hopf algebra structure over `k` (nor over `k̄`). -/
theorem blobAlgebra_admitsHopf_iff (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : Module.finrank k V = 2) :
    (∀ n : ℕ, AdmitsHopfAlgebra k (BlobAlgebra k V n) ↔ n ≤ 2) ∧
      ¬AdmitsHopfAlgebra k (BlobAlgebra k V 4) := by
  sorry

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
  sorry

/-- **Theorem 7 (Character-count divisibility obstruction for split semisimple Hopf algebras).**
If a finite multimatrix algebra `∏ᵢ M_{dᵢ}(k)` over a characteristic-zero field `k` admits a Hopf
algebra structure, the number of `1`-dimensional blocks `|G(A*)|` divides the total dimension
`∑ᵢ dᵢ²` (for instance excluding any Hopf structure on `k × k × M₃(k)` of dimension `11` or
`k × k × k × M₂(k)` of dimension `7`, via the winding-automorphism trace dichotomy). -/
theorem multimatrix_character_count_dvd_finrank (k : Type u) [Field k] [CharZero k]
    {r : ℕ} (d : Fin r → ℕ) (h : AdmitsHopfAlgebra k (MultiMatrix k d)) :
    Fintype.card {i : Fin r // d i = 1} ∣ ∑ i : Fin r, d i ^ 2 := by
  sorry

/-- **Theorem 8 (Universal Multiplicity-One Rigidity for Bohm-Nill-Szlachanyi Weak Hopf Algebras).**
Over ANY field `k` (arbitrary characteristic, no finite-dimensionality or semisimplicity assumed),
every weak Hopf algebra `W` on `A` whose monoidal unit `A_t` is simple and which admits at least
one `1`-dimensional representation `χ : A →ₐ[k] k` satisfies `Δ(1) = 1 ⊗ 1` and induces a genuine
Hopf algebra structure on `A`. -/
theorem simpleUnit_weakHopf_rigidity (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    (W : WeakHopfAlgebra k A) (hS : W.HasSimpleUnit) (χ : A →ₐ[k] k) :
    W.comul 1 = 1 ⊗ₜ[k] 1 ∧ AdmitsHopfAlgebra k A := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow424869

end
