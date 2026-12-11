import GapReaderRD2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReaderRD2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReaderRD2 "article.tex" using GapReaderRD2.Proofs
