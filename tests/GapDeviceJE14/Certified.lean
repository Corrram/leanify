import GapDeviceJE14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE14 "article.tex" using GapDeviceJE14.Proofs
