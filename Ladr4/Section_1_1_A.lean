import Mathlib.Tactic

namespace Section_1_1

/--
1.1 定义 复数

一个*复数*是一个有序对$`(a, b)`，其中$`a, b ∈ ℝ`，不过我们会把这写成$`a + bi`.
全体复数所构成的集合用$`ℂ`表示，$`ℂ = \{a + bi : a, b ∈ ℝ\}`
-/
structure Complex where
    real : ℝ
    imag : ℝ

theorem Complex.eq_iff (a b : Complex) : a = b ↔ a.real = b.real ∧ a.imag = b.imag := by
    refine ⟨by aesop, ?_⟩
    intro ⟨h1, h2⟩
    change ⟨a.real, a.imag⟩ = (⟨b.real, b.imag⟩ : Complex)
    simp [h1, h2]

instance Complex.instOfNat {n : ℕ} : OfNat Complex n where
    ofNat := ⟨n, 0⟩

instance Complex.instCoeReal : Coe ℝ Complex where
    coe r := ⟨r, 0⟩

instance Complex.instZero : Zero Complex := ⟨0, 0⟩

instance Complex.instOne : One Complex := ⟨1, 0⟩

abbrev Complex.i : Complex := ⟨0, 1⟩

/--
1.1 定义 复数加法

$`ℂ`上的*加法*定义为
$$`(a + bi) + (c + di) = (a + c) + (b + d)i`
其中$`a, b, c, d ∈ ℝ`
-/
abbrev Complex.add (a b : Complex) : Complex := ⟨a.real + b.real, a.imag + b.imag⟩

/--
1.1 定义 复数乘法

$`ℂ`上的*乘法*定义为
$$`(a + bi)(c + di) = (ac - bd) + (ad + bc)i`
其中$`a, b, c, d ∈ ℝ`
-/
abbrev Complex.mul (a b : Complex) : Complex := ⟨a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real⟩

instance Complex.instAdd : Add Complex where add := add

instance Complex.instMul : Mul Complex where mul := mul

example : Complex.i * Complex.i = (-1 : ℝ) := by
    change Complex.mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨-1, 0⟩
    simp

/--
1.2 例：复数的算数运算
-/
example : ⟨2, 3⟩ * ⟨4, 5⟩ = (⟨-7, 22⟩ : Complex) := by
    change Complex.mul ⟨2, 3⟩ ⟨4, 5⟩ = ⟨-7, 22⟩
    simp; ring; tauto

/--
1.3 复数的算数性质

加法交换性
-/
theorem Complex.add_comm (a b : Complex) : a + b = b + a := by
    change a.add b = b.add a
    simp; ring; tauto

/--
1.3 复数的算数性质

乘法交换性
-/
theorem Complex.mul_comm (a b : Complex) : a * b = b * a := by
    change a.mul b = b.mul a
    simp; ring; tauto

/--
1.3 复数的算数性质

加法结合性
-/
theorem Complex.add_assoc (a b c : Complex) : (a + b) + c = a + (b + c) := by
    change (a.add b).add c = a.add (b.add c)
    simp; ring; tauto

/--
1.3 复数的算数性质

乘法结合性
-/
theorem Complex.mul_assoc (a b c : Complex) : (a * b) * c = a * (b * c) := by
    change (a.mul b).mul c = a.mul (b.mul c)
    simp; ring; tauto

/--
1.3 复数的算数性质

加法恒等元
-/
@[simp]
theorem Complex.add_zero (a : Complex) : a + 0 = a :=by
    change a.add ⟨0, 0⟩ = a
    simp [Complex.add]

@[simp]
theorem Complex.zero_add (a : Complex) : 0 + a = a := by
    change (⟨0, 0⟩ : Complex).add a = a
    simp [Complex.add]

/--
1.3 复数的算数性质

乘法恒等元
-/
@[simp]
theorem Complex.mul_one (a : Complex) : a * 1 = a := by
    change a.mul ⟨1, 0⟩ = a
    simp [Complex.mul]

@[simp]
theorem Complex.one_mul (a : Complex) : 1 * a = a := by
    change (⟨1, 0⟩ : Complex).mul a = a
    simp [Complex.mul]

/--
1.3 复数的算数性质

加法逆元
-/
theorem Complex.add_inv (a : Complex) : ∃ b : Complex, a + b = 0 := by
    use ⟨-a.real, -a.imag⟩
    change a.add ⟨-a.real, -a.imag⟩ = ⟨0, 0⟩
    simp [Complex.add]

/--
1.3 复数的算数性质

乘法逆元
-/
theorem Complex.mul_inv (a : Complex) (ha : a ≠ 0) : ∃ b : Complex, a * b = 1 := by
    let b : Complex := ⟨a.real / (a.real * a.real + a.imag * a.imag), -a.imag / (a.real * a.real + a.imag * a.imag)⟩
    use b
    change a.mul b = ⟨1, 0⟩
    simp [Complex.mul, b]; ring; simp
    have : a.real ^ 2 + a.imag ^ 2 ≠ 0 := by
        by_contra
        have : a.real = 0 ∧ a.imag = 0 := sq_add_sq_eq_zero.mp this
        change a.real = (0 : Complex).real ∧ a.imag = (0 : Complex).imag at this
        rw [← eq_iff] at this
        contradiction
    field

end Section_1_1
