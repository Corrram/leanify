import GapDeviceVA4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA4 "article.tex" using GapDeviceVA4.Proofs
