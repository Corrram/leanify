import GapDeviceX1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX1 "article.tex" using GapDeviceX1.Proofs
