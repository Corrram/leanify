import GapUnblockJB1676.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1676.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1676 "article.tex" using GapUnblockJB1676.Proofs
