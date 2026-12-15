import GapDeviceVA11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA11 "article.tex" using GapDeviceVA11.Proofs
