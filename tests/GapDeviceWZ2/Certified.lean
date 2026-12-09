import GapDeviceWZ2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ2 "article.tex" using GapDeviceWZ2.Proofs
