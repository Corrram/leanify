import GapUnblockJB116.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB116.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB116 "article.tex" using GapUnblockJB116.Proofs
