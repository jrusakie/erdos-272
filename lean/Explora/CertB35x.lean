import Explora.CertB35x0
import Explora.CertB35x1

/-! Sum of the blocks of `rows35`. -/
namespace Cert.Filas35D
noncomputable def Sf : Nat := ((((f0 + f1) + (f2 + f3)) + ((f4 + f5) + (f6 + f7))) + (((f8 + f9) + (f10 + f11)) + ((f12 + f13) + (f14 + (f15 + f16)))))
noncomputable def Si : Nat := ((((i0 + i1) + (i2 + i3)) + ((i4 + i5) + (i6 + i7))) + (((i8 + i9) + (i10 + i11)) + ((i12 + i13) + (i14 + (i15 + i16)))))
noncomputable def Sd : Nat := ((((d0 + d1) + (d2 + d3)) + ((d4 + d5) + (d6 + d7))) + (((d8 + d9) + (d10 + d11)) + ((d12 + d13) + (d14 + (d15 + d16)))))
noncomputable def Sp : Nat := ((((p0 + p1) + (p2 + p3)) + ((p4 + p5) + (p6 + p7))) + (((p8 + p9) + (p10 + p11)) + ((p12 + p13) + (p14 + (p15 + p16)))))
noncomputable def Sm : Nat := ((((m0 + m1) + (m2 + m3)) + ((m4 + m5) + (m6 + m7))) + (((m8 + m9) + (m10 + m11)) + ((m12 + m13) + (m14 + (m15 + m16)))))
theorem total : Bloque 36 35 F C todo Sf Si Sd Sp Sm :=
  ((((B0.une B1).une (B2.une B3)).une ((B4.une B5).une (B6.une B7))).une (((B8.une B9).une (B10.une B11)).une ((B12.une B13).une (B14.une (B15.une B16)))))
end Cert.Filas35D
