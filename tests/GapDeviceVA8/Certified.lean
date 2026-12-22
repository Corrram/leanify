import GapDeviceVA8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA8 "article.tex" using GapDeviceVA8.Proofs
