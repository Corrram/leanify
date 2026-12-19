import GapUnblockJB450.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB450.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB450 "article.tex" using GapUnblockJB450.Proofs
