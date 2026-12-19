import GapCompatibleSystemSplittings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompatibleSystemSplittings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompatibleSystemSplittings "article.tex" using GapCompatibleSystemSplittings.Proofs
