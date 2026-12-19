import GapGraphIncidenceEntries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphIncidenceEntries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphIncidenceEntries "article.tex" using GapGraphIncidenceEntries.Proofs
