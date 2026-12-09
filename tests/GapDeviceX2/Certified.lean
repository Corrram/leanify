import GapDeviceX2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX2 "article.tex" using GapDeviceX2.Proofs
