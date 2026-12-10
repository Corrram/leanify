import GapDeviceWZ4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ4 "article.tex" using GapDeviceWZ4.Proofs
