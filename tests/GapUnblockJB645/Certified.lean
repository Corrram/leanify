import GapUnblockJB645.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB645.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB645 "article.tex" using GapUnblockJB645.Proofs
