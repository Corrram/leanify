import GapDeviceVA3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA3 "article.tex" using GapDeviceVA3.Proofs
