import GapDeviceWZ1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ1 "article.tex" using GapDeviceWZ1.Proofs
