import GapInjectiveExtendedAugmentation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectiveExtendedAugmentation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectiveExtendedAugmentation "article.tex" using GapInjectiveExtendedAugmentation.Proofs
