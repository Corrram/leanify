import GapUnblockJB914.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB914.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB914 "article.tex" using GapUnblockJB914.Proofs
