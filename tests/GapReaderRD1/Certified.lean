import GapReaderRD1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReaderRD1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReaderRD1 "article.tex" using GapReaderRD1.Proofs
