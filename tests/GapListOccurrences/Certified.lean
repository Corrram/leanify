import GapListOccurrences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapListOccurrences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapListOccurrences "article.tex" using GapListOccurrences.Proofs
