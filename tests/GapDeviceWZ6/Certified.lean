import GapDeviceWZ6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ6 "article.tex" using GapDeviceWZ6.Proofs
