import GapDeviceJE43.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE43.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE43 "article.tex" using GapDeviceJE43.Proofs
