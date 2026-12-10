import GapDeviceQB1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQB1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQB1 "article.tex" using GapDeviceQB1.Proofs
