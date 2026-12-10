import GapDeviceWZ5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ5 "article.tex" using GapDeviceWZ5.Proofs
