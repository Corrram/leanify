import GapDeviceJE37.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE37.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE37 "article.tex" using GapDeviceJE37.Proofs
