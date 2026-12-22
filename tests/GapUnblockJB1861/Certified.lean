import GapUnblockJB1861.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1861.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1861 "article.tex" using GapUnblockJB1861.Proofs
